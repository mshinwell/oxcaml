/-
                                   OxCaml
                                Jane Street

                                MIT License

  Copyright (c) 2026 Jane Street Group LLC
  opensource-contacts@janestreet.com

  Permission is hereby granted, free of charge, to any person obtaining a
  copy of this software and associated documentation files (the "Software"),
  to deal in the Software without restriction, including without limitation
  the rights to use, copy, modify, merge, publish, distribute, sublicense,
  and/or sell copies of the Software, and to permit persons to whom the
  Software is furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included
  in all copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
  THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
  FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
  DEALINGS IN THE SOFTWARE.
-/

/-
Dumps the code of a Lean module, and everything it depends on, as
s-expressions for [ocamlopt] to translate into Flambda 2.

The code is taken from the end of the mono phase of the Lean compiler (so
after lambda lifting) and then put through Lean's own [toImpure] and
[explicitBoxing] passes, so that constructor layouts and boxing are decided
by Lean; no reference counting has been inserted at that point.

An OxCaml interface for the module is written alongside: it has one value for
each declaration marked [root], in the order they appear in the output.

Usage: lean --run LcnfExport.lean MODULE OUTPUT.lcnf
(with LEAN_PATH giving the directory of MODULE's .olean file; this also writes
OUTPUT.mli)
-/
import Lean
open Lean Compiler LCNF

namespace LcnfExport

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def quote (s : String) : String := Id.run do
  let mut out := "\""
  for b in s.toUTF8.data do
    if b == 34 then out := out ++ "\\\""
    else if b == 92 then out := out ++ "\\\\"
    else if b >= 32 && b < 127 then out := out.push (Char.ofNat b.toNat)
    else
      out := (out ++ "\\x").push (hexDigit (b.toNat / 16))
        |>.push (hexDigit (b.toNat % 16))
  return out ++ "\""

def qname (n : Name) : String := quote (n.toString (escape := false))

def tyStr (e : Expr) : String :=
  match e with
  | .const n _ => qname n
  | _ => quote (toString e)

structure State where
  fvars : Std.HashMap FVarId Nat := {}
  /-- Types being matched on, by scrutinee, recorded from the mono code. -/
  casesTypes : Std.HashMap FVarId Name := {}
  /-- Structure types being projected from, by the variable projected from,
  recorded from the mono code. -/
  projTypes : Std.HashMap FVarId Name := {}

abbrev M := StateRefT State CoreM

def fv (x : FVarId) : M String := do
  match (← get).fvars[x]? with
  | some n => return toString n
  | none =>
    let n := (← get).fvars.size
    modify fun s => { s with fvars := s.fvars.insert x n }
    return toString n

def binder (x : FVarId) (name : Name) (type : Expr) : M String :=
  return s!"{← fv x} {qname name} {tyStr type}"

def arg : Arg .impure → M String
  | .fvar x => fv x
  | _ => pure "erased"

def args (xs : Array (Arg .impure)) : M String := do
  let mut out := ""
  for x in xs do out := out ++ " " ++ (← arg x)
  return out

/-- The scalar fields of a constructor, as (byte offset, type) pairs. -/
def scalarFields (ctorName : Name) : CoreM String := do
  try
    let ⟨_, fields⟩ ← getCtorLayout ctorName
    let mut out := ""
    for f in fields do
      match f with
      | .scalar _ offset type => out := out ++ s!" ({offset} {tyStr type})"
      | _ => pure ()
    return out
  catch _ => return ""

/-- The index of a constructor among the constructors of its type that have
the same shape (with or without fields), which is how OxCaml numbers
constructors. -/
def ctorTag (ctorName : Name) (cidx : Nat) (isRef : Bool) : CoreM Nat := do
  let some (.ctorInfo cv) := (← getEnv).find? ctorName | return cidx
  let some (.inductInfo info) := (← getEnv).find? cv.induct | return cidx
  let mut tag := 0
  for c in info.ctors do
    if c == ctorName then return tag
    try
      let ⟨i, _⟩ ← getCtorLayout c
      if i.isRef == isRef then tag := tag + 1
    catch _ => return cidx
  return cidx

def ctorInfo (i : CtorInfo) : M String :=
  return s!"(ctor {qname i.name} {i.cidx} {← ctorTag i.name i.cidx i.isRef} \
    {i.size} {i.usize} {i.ssize} \
    (scalars{← scalarFields i.name}))"

/-- All constructors of an inductive type, as (index, has fields) pairs. -/
def allCtors (typeName : Name) : CoreM String := do
  let some (.inductInfo info) := (← getEnv).find? typeName | return ""
  let mut out := ""
  for c in info.ctors do
    try
      let ⟨i, _⟩ ← getCtorLayout c
      let tag ← ctorTag c i.cidx i.isRef
      out := out ++ s!" ({i.cidx} {if i.isRef then "block" else "imm"} {tag})"
    catch _ => return ""
  return out

/-- The constructor of a structure being projected from, when the mono code
says which structure that is. -/
def projCtor (x : FVarId) : M String := do
  let some typeName := (← get).projTypes[x]? | return ""
  let some (.inductInfo info) := (← getEnv).find? typeName | return ""
  let [c] := info.ctors | return ""
  try
    let ⟨i, _⟩ ← getCtorLayout c
    return s!" {← ctorInfo i}"
  catch _ => return ""

def lit : LitValue → String
  | .nat n => s!"(nat {quote (toString n)})"
  | .str s => s!"(str {quote s})"
  | .uint8 n => s!"(u8 {n})"
  | .uint16 n => s!"(u16 {n})"
  | .uint32 n => s!"(u32 {n})"
  | .uint64 n => s!"(u64 {n})"
  | .usize n => s!"(usize {n})"
  | .byteArray _ => "(bytes)"

def value : LetValue .impure → M String
  | .lit v => pure (lit v)
  | .erased => pure "(erased)"
  | .fvar f xs => return s!"(ap {← fv f}{← args xs})"
  | .ctor i xs _ => return s!"(mk {← ctorInfo i}{← args xs})"
  | .oproj i x _ => return s!"(oproj {i} {← fv x}{← projCtor x})"
  | .uproj i x _ => return s!"(uproj {i} {← fv x}{← projCtor x})"
  | .sproj n off x _ => return s!"(sproj {n} {off} {← fv x}{← projCtor x})"
  | .fap f xs _ => return s!"(fap {qname f}{← args xs})"
  | .pap f xs _ => return s!"(pap {qname f}{← args xs})"
  | .box ty x _ => return s!"(box {tyStr ty} {← fv x})"
  | .unbox x _ => return s!"(unbox {← fv x})"
  | .reset .. | .reuse .. | .isShared .. | .proj .. | .const .. =>
    pure "(unsupported)"

partial def code : Code .impure → M String
  | .let d k =>
    return s!"(let {← binder d.fvarId d.binderName d.type} {← value d.value}\n\
      {← code k})"
  | .jp d k => do
    let mut ps := ""
    for p in d.params do
      ps := ps ++ s!"({← binder p.fvarId p.binderName p.type})"
    return s!"(jp {← fv d.fvarId} ({ps})\n{← code d.value}\n{← code k})"
  | .jmp j xs => return s!"(jmp {← fv j}{← args xs})"
  | .cases c => do
    -- The type matched on: that of the constructor of any alternative, or
    -- failing that what the mono code said about the variable.
    let fromAlts ← c.alts.findSomeM? fun a => do
      match a with
      | .ctorAlt i _ _ =>
        let some (.ctorInfo info) := (← getEnv).find? i.name | return none
        return some info.induct
      | _ => return none
    let ctors ←
      match fromAlts <|> (← get).casesTypes[c.discr]? with
      | some typeName => allCtors typeName
      | none => pure ""
    let mut alts := ""
    for a in c.alts do
      match a with
      | .ctorAlt i k _ => alts := alts ++ s!"\n(alt {← ctorInfo i} {← code k})"
      | .default k => alts := alts ++ s!"\n(default {← code k})"
      | .alt .. => alts := alts ++ "\n(unsupported)"
    return s!"(cases {← fv c.discr} (ctors{ctors}){alts})"
  | .return x => return s!"(ret {← fv x})"
  | .unreach _ => pure "(unreach)"
  | .uset x i y k _ => return s!"(uset {← fv x} {i} {← fv y}\n{← code k})"
  | .sset x n off y ty k _ =>
    return s!"(sset {← fv x} {n} {off} {← fv y} {tyStr ty}\n{← code k})"
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun .. =>
    pure "(unsupported)"

partial def collectCases (c : Code .pure) : M Unit := do
  match c with
  | .let d k =>
    if let .proj typeName _ x := d.value then
      modify fun s => { s with projTypes := s.projTypes.insert x typeName }
    collectCases k
  | .jp d k | .fun d k _ => collectCases d.value; collectCases k
  | .cases cs =>
    modify fun s =>
      { s with casesTypes := s.casesTypes.insert cs.discr cs.typeName }
    for a in cs.alts do
      match a with
      | .alt _ _ k _ | .default k => collectCases k
      | .ctorAlt _ k _ => collectCases k
  | _ => pure ()

partial def deps (c : Code .impure) (acc : Array Name) : Array Name :=
  match c with
  | .let d k =>
    let acc :=
      match d.value with
      | .fap f _ _ | .pap f _ _ => acc.push f
      | _ => acc
    deps k acc
  | .jp d k => deps k (deps d.value acc)
  | .cases cs =>
    cs.alts.foldl (init := acc) fun acc a =>
      match a with
      | .ctorAlt _ k _ | .default k => deps k acc
      | .alt _ _ k _ => deps k acc
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => deps k acc
  | _ => acc

def externName (d : ExternAttrData) : String :=
  match getExternEntryFor d `c with
  | some (.standard _ fn) => s!"(extern {quote fn})"
  | some (.inline _ pat) => s!"(extern-inline {quote pat})"
  | _ => "(extern-opaque)"

def params (ps : Array (Param .impure)) : M String := do
  let mut out := ""
  for p in ps do out := out ++ s!"({← binder p.fvarId p.binderName p.type})"
  return out

/-- The type whose constructor indexes a declaration computes. -/
def ctorIdxType? : Name → Option Name
  | .str (.str typeName "ctorIdx") "_impl" => some typeName
  | _ => none

/-- Lean implements [T.ctorIdx] by reading the tag of the value, which is not
the constructor index given how constructors are numbered here (see
[ctorTag]). This is an implementation that matches on the value instead. -/
def ctorIdxBody (d : Decl .impure) : M (Option String) := do
  let some typeName := ctorIdxType? d.name | return none
  if isRuntimeBuiltinType typeName then return none
  let some (.inductInfo info) := (← getEnv).find? typeName | return none
  let some param := d.params.back? | return none
  if info.ctors.isEmpty then return none
  try
    let mut alts := ""
    for c in info.ctors do
      let layout ← getCtorLayout c
      let x ← fv (← mkFreshFVarId)
      alts := alts ++ s!"\n(alt {← ctorInfo layout.ctorInfo} \
        (let {x} \"_x\" \"tagged\" (nat {quote (toString layout.ctorInfo.cidx)})\n\
        (ret {x})))"
    return some s!"(code\n(cases {← fv param.fvarId} (ctors{← allCtors typeName}){alts}))"
  catch _ => return none

/-- The [IO] action that computes the value of a declaration made with
[initialize], if it is one. -/
def initFn? (n : Name) : CoreM (Option Name) := do
  let env ← getEnv
  return getInitFnNameFor? env n <|> getBuiltinInitFnNameFor? env n

/-- The source file of a module, relative to the root of its package. -/
def moduleFile (modName : Name) : String :=
  let parts := modName.components.map (·.toString (escape := false))
  "/".intercalate parts ++ ".lean"

/-- A name without its last component. The compiler adds suffixes to hygienic
names before their macro scopes. -/
def parentName (n : Name) : Name :=
  if n.hasMacroScopes then
    let view := extractMacroScopes n
    if view.name.isAnonymous then .anonymous
    else { view with name := view.name.getPrefix }.review
  else n.getPrefix

/-- The source range of a declaration as [(loc FILE LINE COL END_LINE END_COL)]
(lines from 1, columns from 0), or [(noloc)]. A declaration made by the
compiler, such as [f._lam_0], [f._boxed] or [f._at_.g.spec_0], gets the range
of the declaration it was derived from: the longest prefix of its name that
has one. -/
partial def declLoc (n : Name) : CoreM String := do
  if n.isAnonymous then return "(noloc)"
  let some ranges ← findDeclarationRanges? n | declLoc (parentName n)
  let env ← getEnv
  let file := match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx]?.map moduleFile).getD ""
    | none => ""
  if file.isEmpty then return "(noloc)"
  let r := ranges.range
  return s!"(loc {quote file} {r.pos.line} {r.pos.column} \
    {r.endPos.line} {r.endPos.column})"

def inlineAttrStr : Option InlineAttributeKind → String
  | none => "default"
  | some .inline => "inline"
  | some .noinline => "noinline"
  | some .macroInline => "macro_inline"
  | some .inlineIfReduce => "inline_if_reduce"
  | some .alwaysInline => "always_inline"

def decl (isRoot : Bool) (d : Decl .impure) : M String := do
  let init ← if d.params.isEmpty then initFn? d.name else pure none
  let body ←
    match init, d.value, ← ctorIdxBody d with
    | some f, _, _ => pure s!"(init {qname f})"
    | none, _, some body => pure body
    | none, .code c, none => pure s!"(code\n{← code c})"
    | none, .extern data, none => pure (externName data)
  return s!"(decl {qname d.name} {if isRoot then "root" else "dep"} \
    ({← params d.params}) {tyStr d.type} {← declLoc d.name} \
    {inlineAttrStr d.inlineAttr?}\n{body})\n"

/-- Whether a type has both constructors that are immediate and constructors
that are blocks, in which case tags are not constructor indexes. -/
def hasMixedCtors (typeName : Name) : CoreM Bool := do
  if isRuntimeBuiltinType typeName then return false
  let some (.inductInfo info) := (← getEnv).find? typeName | return false
  try
    let isRef ← info.ctors.mapM fun c => return (← getCtorLayout c).ctorInfo.isRef
    return isRef.contains true && isRef.contains false
  catch _ => return false

/-- [T.ctorIdx] gets inlined, leaving calls to [getObjTagNat] (see
[ctorIdxBody]). Those on types where the tag is not the constructor index are
turned back into calls to the implementation of [T.ctorIdx]; the type is that
of the argument. -/
partial def restoreCtorIdx (declName : Name) (types : Std.HashMap FVarId Expr)
    (c : Code .pure) : CoreM (Code .pure) := do
  let addParams (ps : Array (Param .pure)) :=
    ps.foldl (init := types) fun types p => types.insert p.fvarId p.type
  let visitFun : FunDecl .pure → CoreM (FunDecl .pure)
    | .mk fvarId binderName ps type value =>
      return .mk fvarId binderName ps type (← restoreCtorIdx declName (addParams ps) value)
  match c with
  | .let d k =>
    let value ← match d.value with
      | .const ``getObjTagNat _ #[_, .fvar x] _ =>
        match (types[x]?.map (·.getAppFn) : Option Expr) with
        | some (.const typeName _) =>
          let impl := typeName ++ `ctorIdx ++ `_impl
          match ← hasMixedCtors typeName, ← getMonoDecl? impl with
          | true, some implDecl =>
            let erased := Array.replicate (implDecl.params.size - 1) Arg.erased
            pure (.const impl [] (erased.push (.fvar x)))
          | true, none =>
            IO.eprintln s!"LcnfExport: {declName}: no {impl} to use instead of getObjTagNat"
            pure d.value
          | false, _ => pure d.value
        | _ =>
          IO.eprintln s!"LcnfExport: {declName}: getObjTagNat on a value of unknown type"
          pure d.value
      | value => pure value
    return .let { d with value } (← restoreCtorIdx declName (types.insert d.fvarId d.type) k)
  | .fun d k _ => return .fun (← visitFun d) (← restoreCtorIdx declName types k)
  | .jp d k => return .jp (← visitFun d) (← restoreCtorIdx declName types k)
  | .cases (.mk typeName resultType discr alts) =>
    let alts ← alts.mapM fun
      | .alt ctorName ps k _ =>
        return .alt ctorName ps (← restoreCtorIdx declName (addParams ps) k)
      | .default k => return .default (← restoreCtorIdx declName types k)
      | alt => pure alt
    return .cases (.mk typeName resultType discr alts)
  | c => return c

/-- Lowers one mono declaration; may yield auxiliary declarations too. -/
def lower (d : Decl .pure) : M (Array (Decl .impure)) := do
  let d ← if (ctorIdxType? d.name).isSome then pure d else
    let types := d.params.foldl (init := {}) fun types p => types.insert p.fvarId p.type
    let value ← liftM (m := CoreM) (d.value.mapCodeM (restoreCtorIdx d.name types))
    pure { d with value }
  -- The declaration was loaded with the variable identifiers it was compiled
  -- with, which the ones made by the passes below could clash with.
  let d ← d.internalize.run (phase := .mono)
  if let .code c := d.value then collectCases c
  let act : CompilerM (Array (Decl .impure)) := do
    let ds ← withPhase .mono (toImpure.run #[d])
    -- Callers decide whether to use the [_boxed] version of a declaration from
    -- its stored signature, which records borrowed parameters; make the
    -- declaration agree, so that the same boxed versions get generated here.
    let ds ← ds.mapM fun (d : Decl .impure) => do
      match ← getImpureSignature? d.name with
      | some sig =>
        if sig.params.size == d.params.size then
          let params := Array.zipWith
            (fun (p q : Param .impure) => { p with borrow := q.borrow })
            d.params sig.params
          pure { d with params }
        else pure d
      | none => pure d
    withPhase .impure (explicitBoxing.run ds)
  act.run (phase := .mono)

/-- The name of the OxCaml compilation unit for a Lean module: the components
of its name separated by double underscores, as Dune names the modules of a
library. [Init.Data.List.Basic] is [Init__Data__List__Basic]. -/
def unitName (modName : Name) : String :=
  ("__".intercalate (modName.components.map (·.toString (escape := false)))).capitalize

/-- The unit that provides a declaration, when it is not compiled with the
current module. -/
def importedFrom? (current : ModuleIdx) (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  if idx == current then return none
  let some modName := env.header.moduleNames[idx]? | return none
  -- A function of the runtime is called directly from every unit.
  let base := match n with
    | .str p "_boxed" => p
    | _ => n
  if let some d ← getMonoDecl? base then
    if d.value matches .extern .. then return none
  return some (unitName modName)

/-- The module and unit that provide a constant, when it is not compiled with
the current module. -/
def foreignUnit? (n : Name) : CoreM (Option (ModuleIdx × String)) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  let some modName := env.header.moduleNames[idx]? | return none
  return some (idx, unitName modName)

/-- A reference to a declaration compiled in another unit. -/
def importDecl (n : Name) (unit : String) : M (Option String) := do
  let (base, boxed) :=
    match n with
    | .str p "_boxed" => (p, true)
    | _ => (n, false)
  let some sig ← getImpureSignature? base | return none
  -- As Lean does for boxed versions: scalars become objects.
  let boxedType (type : Expr) :=
    match boxed, type with
    | false, _ => type
    | true, .const n _ =>
      if [`obj, `tobj, `tagged, `lcErased].contains n then type
      else if n == `lcVoid then .const `tagged []
      else .const `tobj []
    | true, _ => type
  let mut ps := ""
  for p in sig.params do
    ps := ps ++ s!"({← binder p.fvarId p.binderName (boxedType p.type)})"
  return some s!"(decl {qname n} dep ({ps}) {tyStr (boxedType sig.type)} \
    (noloc) default\n(import {quote unit}))\n"

def baseName (n : Name) : Name :=
  match n with
  | .str p "_boxed" => p
  | _ => n

/-! The OxCaml interface.

Lean values are represented in the way OxCaml would represent values of the
corresponding OxCaml types, so the types of the exported declarations can be
written down for OxCaml clients. Types are translated from the Lean types of
the declarations, following the reductions and erasures the Lean compiler
does ([toLCNFType], [toMonoType] and [toImpureType]); anything whose
representation is not known to match an OxCaml type becomes [Obj.t]. -/

/-- OxCaml types. -/
inductive Ty where
  | var (name : String)
  | con (name : String) (args : List Ty)
  | arrow (dom cod : Ty)
  | tuple (tys : List Ty)
  /-- Types, proofs and the like, which are all represented as [()]. -/
  | erased
  /-- The "world" token of [ST] and [IO]: passed as [()], never stored. -/
  | void
  | obj
  deriving Inhabited

def paren (b : Bool) (s : String) : String := if b then s!"({s})" else s

/-- [prec] is 0 where an arrow may appear, 1 where a tuple may, else 2. -/
partial def Ty.print (prec : Nat) : Ty → String
  | .var n => "'" ++ n
  | .con n [] => n
  | .con n [a] => s!"{a.print 2} {n}"
  | .con n as => s!"({", ".intercalate (as.map (·.print 0))}) {n}"
  | .arrow a b => paren (prec > 0) s!"{a.print 1} -> {b.print 0}"
  | .tuple ts => paren (prec > 1) (" * ".intercalate (ts.map (·.print 2)))
  | .erased | .void => "unit"
  | .obj => "Obj.t"

partial def Ty.hasObj : Ty → Bool
  | .obj => true
  | .con _ as | .tuple as => as.any hasObj
  | .arrow a b => a.hasObj || b.hasObj
  | .var _ | .erased | .void => false

def Ty.isErased : Ty → Bool
  | .erased | .void => true
  | _ => false

def keywords : List String :=
  ["and", "as", "asr", "assert", "begin", "class", "constraint", "do", "done",
   "downto", "else", "end", "exception", "exclave_", "external", "false",
   "for", "fun", "function", "functor", "global_", "if", "in", "include",
   "inherit", "initializer", "kind_abbrev_", "kind_of_", "land", "lazy", "let",
   "local_", "lor", "lsl", "lsr", "lxor", "match", "method", "mod", "module",
   "mutable", "new", "nonrec", "object", "of", "once_", "open", "or",
   "overwrite_", "private", "rec", "sig", "stack_", "struct", "then", "to",
   "true", "try", "type", "unique_", "val", "virtual", "when", "while", "with"]

/-- Names of OxCaml types that the generated types must not shadow. -/
def reservedTypes : List String :=
  ["array", "bool", "bytes", "char", "exn", "float", "float32", "floatarray",
   "iarray", "int", "int8", "int16", "int32", "int64", "lazy_t", "list",
   "nativeint", "option", "or_null", "result", "string", "unit"]

/-- Converts camel case to snake case and replaces the characters that cannot
appear in an OxCaml identifier. -/
def snake (s : String) : String := Id.run do
  let mut out := ""
  let mut prevLower := false
  for c in s.toList do
    if c.isUpper then
      if prevLower then out := out.push '_'
      out := out.push c.toLower
    else if c.isLower || c.isDigit || c == '_' || c == '\'' then
      out := out.push c
    else if c == '?' then out := out ++ "_opt"
    else if c == '!' then out := out ++ "_exn"
    else if c == '.' then out := out.push '_'
    else out := out ++ "_u" ++ String.ofList (Nat.toDigits 16 c.toNat)
    prevLower := c.isLower || c.isDigit
  return out

def nameParts : Name → List String
  | .anonymous => []
  | .str p s => nameParts p ++ [s]
  | .num p n => nameParts p ++ [toString n]

/-- A lowercase OxCaml identifier for a Lean name. -/
def lowerIdent (reserved : List String) (n : Name) : String :=
  let s := "_".intercalate ((nameParts n.eraseMacroScopes).map snake)
  let s := if s.isEmpty || s == "_" || !(s.front.isLower || s.front == '_')
    then "x" ++ s else s
  if reserved.contains s then s ++ "_" else s

def upperIdent (n : Name) : String :=
  let s := lowerIdent [] n
  if s.front.isLower then s.capitalize else "C" ++ s

/-- [s], or [s] with the first numeric suffix that makes [used] false. -/
def fresh (used : String → Bool) (s : String) : String := Id.run do
  if !used s then return s
  let mut i := 2
  while used s!"{s}_{i}" do i := i + 1
  return s!"{s}_{i}"

def tyVarName (used : String → Bool) (n : Name) : String :=
  let greek := [('α', "a"), ('β', "b"), ('γ', "c"), ('δ', "d"), ('ε', "e"),
    ('σ', "s"), ('τ', "t"), ('ι', "i"), ('κ', "k"), ('μ', "m"), ('ρ', "r"),
    ('φ', "f"), ('ψ', "p"), ('ω', "w")]
  let s := n.eraseMacroScopes.toString (escape := false)
  let s := String.join (s.toList.map fun c =>
    match greek.lookup c with
    | some g => g
    | none => String.singleton c)
  let s := String.ofList ((snake s).toList.filter fun c => c.isAlphanum || c == '_')
  let s := if s.isEmpty || !s.front.isLower then "t" ++ s else s
  fresh used (if keywords.contains s then s ++ "_" else s)

/-- An inductive type of the module that has an OxCaml type declaration.
[vars] has an entry for each parameter of the inductive type: the name of the
OxCaml type parameter for it, if it has one (only types do). -/
structure TypeEntry where
  name : String
  vars : Array (Option String)

structure MliState where
  /-- [none] for the types that cannot be declared. -/
  types : Std.HashMap Name (Option TypeEntry) := {}
  typeNames : Std.HashSet String := {}
  ctorNames : Std.HashSet String := {}
  /-- Declarations of variants and records, which form one recursive group. -/
  datas : Array String := #[]
  /-- Abbreviations, which only refer to the types in [datas]. -/
  aliases : Array String := #[]
  /-- The types declared by the interfaces of other units. -/
  foreign : Std.HashMap Name TypeEntry := {}
  foreignModules : Std.HashSet Nat := {}

structure MliContext where
  modIdx : ModuleIdx
  /-- The type variables in scope. -/
  vars : List (FVarId × String) := []
  /-- Whether binders of types should become type variables: only on the spine
  of the type of a declaration, as OxCaml types are prenex. -/
  bind : Bool := false
  /-- Whether to expand the abbreviations of the module instead of naming
  them (in type declarations). -/
  expand : Bool := false
  depth : Nat := 0

abbrev TyM := ReaderT MliContext (StateRefT MliState MetaM)

/-- As in [toLCNFType]. -/
partial def whnfEta (type : Expr) : MetaM Expr := do
  let type ← Meta.withTransparency .all (Meta.whnf type)
  let type' := type.eta
  if type' != type then whnfEta type' else return type

def isTypeBinder (type : Expr) : MetaM Bool := do
  match ← whnfEta type with
  | .sort .zero => return false
  | .sort _ => return true
  | _ => return false

/-- The trivial structure information of a type, if it can be determined.
[toImpure] treats more structures as trivial than [toMono] does. -/
def trivialStructure? (n : Name) : CoreM (Option (Option TrivialStructureInfo)) := do
  try
    match ← hasTrivialImpureStructure? n with
    | some info => return some (some info)
    | none => return some (← hasTrivialStructure? n)
  catch _ => return none

/-- Whether all constructors of a type have a layout that can be described. -/
def hasSimpleLayout (info : InductiveVal) : CoreM Bool := do
  try
    for c in info.ctors do
      let layout ← getCtorLayout c
      if layout.fieldInfo.any (· matches .spilled ..) then return false
    return true
  catch _ => return false

def typeParams (vars : Array (Option String)) : String :=
  match vars.toList.filterMap id with
  | [] => ""
  | [v] => s!"'{v} "
  | vs => s!"({", ".intercalate (vs.map ("'" ++ ·))}) "

/-- The OxCaml type parameters of an inductive type: one for each of its
parameters that is a type. -/
def typeVars (info : InductiveVal) : MetaM (Array (Option String)) :=
  Meta.forallBoundedTelescope info.type (some info.numParams) fun ps _ => do
    let mut vars : Array (Option String) := #[]
    for p in ps do
      if ← isTypeBinder (← Meta.inferType p) then
        let used s := vars.contains (some s)
        vars := vars.push (some (tyVarName used (← p.fvarId!.getUserName)))
      else vars := vars.push none
    return vars

/-- The inductive types of a module that its interface declares as variants
and records, in the order in which they are named. -/
def declaredTypes (modIdx : ModuleIdx) : CoreM (Array (Name × InductiveVal)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, info) in env.constants.toList do
    let .inductInfo info := info | continue
    if env.getModuleIdxFor? n != some modIdx then continue
    if isRuntimeBuiltinType n || info.numIndices != 0 then continue
    let some none ← trivialStructure? n | continue
    if ← hasSimpleLayout info then out := out.push (n, info)
  return out.qsort fun a b => Name.lt a.1 b.1

/-- Records the types declared by the interface of another unit, under the
names that the export of that unit gives them. -/
def loadForeignTypes (modIdx : ModuleIdx) (unit : String) : TyM Unit := do
  if (← get).foreignModules.contains modIdx.toNat then return
  let mut used : Std.HashSet String := {}
  let mut entries := #[]
  for (n, info) in ← declaredTypes modIdx do
    let name := fresh used.contains (lowerIdent (keywords ++ reservedTypes) n)
    used := used.insert name
    entries := entries.push (n, { name := s!"{unit}.{name}", vars := ← typeVars info })
  modify fun s =>
    { s with
      foreignModules := s.foreignModules.insert modIdx.toNat
      foreign := entries.foldl (fun m (n, e) => m.insert n e) s.foreign }

def registerType (n : Name) (info : InductiveVal) : TyM TypeEntry := do
  let vars ← typeVars info
  let name := fresh (← get).typeNames.contains (lowerIdent (keywords ++ reservedTypes) n)
  let entry := { name, vars }
  modify fun s =>
    { s with types := s.types.insert n (some entry), typeNames := s.typeNames.insert name }
  return entry

def ctorName (typeName : String) (n : Name) : TyM String := do
  let short := upperIdent (.str .anonymous n.getString!)
  let used := (← get).ctorNames.contains
  let typeName := String.ofList (typeName.toList.reverse.dropWhile (· == '_')).reverse
  let prefixed := s!"{typeName.capitalize}_{snake short}"
  let name := if used short then fresh used prefixed else short
  modify fun s => { s with ctorNames := s.ctorNames.insert name }
  return name

/-- The OxCaml type of an unboxed constructor field. Such fields are stored
unboxed, after the others. -/
def scalarTy (type : Expr) : Ty :=
  match type with
  | .const ``UInt64 _ => .con "int64_u" []
  | .const ``USize _ => .con "nativeint_u" []
  | .const ``Float _ => .con "float#" []
  | .const ``Float32 _ => .con "float32_u" []
  | _ => .con "int#" []

mutual

/-- The OxCaml type of the values of a Lean type. -/
partial def toTy (type : Expr) : TyM Ty := do
  if ← Meta.isProp type then return .erased
  let type ← whnfEta type
  match type with
  | .sort _ => return .erased
  | .forallE n d b bi =>
    let dom ← withReader (fun c => { c with bind := false }) (toTy d)
    let ctx ← read
    let bindVar ← pure ctx.bind <&&> isTypeBinder d
    Meta.withLocalDecl n bi d fun x => do
      let used s := ctx.vars.any (·.2 == s)
      let vars := if bindVar then (x.fvarId!, tyVarName used n) :: ctx.vars else ctx.vars
      -- As in [toMonoType], functions returning something erased are erased.
      match ← withReader (fun c => { c with vars }) (toTy (b.instantiate1 x)) with
      | .erased => return .erased
      | cod => return .arrow dom cod
  | .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType _) _) => return .void
  | .fvar x =>
    match (← read).vars.lookup x with
    | some v => return .var v
    | none => return .obj
  | _ =>
    match type.getAppFn with
    | .const c us => constTy c us type.getAppArgs
    | _ => return .obj

partial def constTy (c : Name) (us : List Level) (args : Array Expr) : TyM Ty := do
  let arg (i : Nat) : TyM Ty :=
    withReader (fun c => { c with bind := false }) (toTy args[i]!)
  match c, args.size with
  | ``Nat, 0 => return .con "Lean.Nat.t" []
  | ``Int, 0 => return .con "Lean.Int.t" []
  | ``Char, 0 => return .con "Lean.Char.t" []
  | ``ByteArray, 0 => return .con "Lean.Byte_array.t" []
  | ``FloatArray, 0 => return .con "Lean.Float_array.t" []
  | ``String, 0 => return .con "string" []
  | ``UInt8, 0 | ``UInt16, 0 | ``UInt32, 0 => return .con "int" []
  | ``UInt64, 0 => return .con "int64" []
  | ``USize, 0 => return .con "nativeint" []
  | ``Float, 0 => return .con "float" []
  | ``Float32, 0 => return .con "float32" []
  | ``Bool, 0 | ``Decidable, 1 => return .con "bool" []
  | ``PUnit, 0 => return .con "unit" []
  | ``Array, 1 => return .con "Lean.Array.t" [← arg 0]
  | ``Thunk, 1 => return .con "Lean.Thunk.t" [← arg 0]
  | ``Task, 1 => return .con "Lean.Task.t" [← arg 0]
  | ``List, 1 => return .con "list" [← arg 0]
  | ``Option, 1 => return .con "option" [← arg 0]
  | ``Prod, 2 => return .tuple [← arg 0, ← arg 1]
  -- The results of [EST] (and so [IO]) actions.
  | ``EST.Out, 3 => return .con "result" [← arg 2, ← arg 0]
  | _, _ =>
  if isRuntimeBuiltinType c then return .obj
  let some (.inductInfo info) := (← getEnv).find? c | return .obj
  if info.numIndices != 0 || args.size != info.numParams then return .obj
  let ctx ← read
  let inModule := (← getEnv).getModuleIdxFor? c == some ctx.modIdx
  let apply (entry : TypeEntry) : TyM Ty := do
    let mut tys := #[]
    for i in [0:args.size] do
      if entry.vars[i]!.isSome then tys := tys.push (← arg i)
    return .con entry.name tys.toList
  match ← trivialStructure? c with
  | none => return .obj
  | some (some trivial) =>
    if ctx.depth > 32 then return .obj
    if !inModule || ctx.expand then return ← trivialTy trivial us args
    if let some entry := (← get).types[c]? then
      let some entry := entry | return .obj
      return ← apply entry
    let entry ← registerType c info
    let body ← Meta.forallBoundedTelescope info.type (some info.numParams) fun ps _ => do
      let vars := (ps.zip entry.vars).toList.filterMap fun (p, v) => v.map (p.fvarId!, ·)
      withReader (fun c => { c with vars, expand := true })
        (trivialTy trivial (info.levelParams.map mkLevelParam) ps)
    let decl := s!"type {typeParams entry.vars}{entry.name} = {body.print 0}"
    modify fun s => { s with aliases := s.aliases.push decl }
    apply entry
  | some none =>
    if let some entry := (← get).types[c]? then
      let some entry := entry | return .obj
      return ← apply entry
    if !inModule then
      if let some (idx, unit) ← foreignUnit? c then
        loadForeignTypes idx unit
        if let some entry := (← get).foreign[c]? then return ← apply entry
    if !inModule || !(← hasSimpleLayout info) then
      modify fun s => { s with types := s.types.insert c none }
      return .obj
    let entry ← registerType c info
    let body ← dataBody info entry
    let decl := s!"{typeParams entry.vars}{entry.name} ={body}"
    modify fun s => { s with datas := s.datas.push decl }
    apply entry

/-- The type of the only relevant field of a trivial structure. -/
partial def trivialTy (trivial : TrivialStructureInfo) (us : List Level)
    (args : Array Expr) : TyM Ty := do
  let some (.ctorInfo ctor) := (← getEnv).find? trivial.ctorName | return .obj
  if us.length != ctor.levelParams.length then return .obj
  let type := ctor.type.instantiateLevelParams ctor.levelParams us
  let type ← Meta.instantiateForall type args[*...trivial.numParams]
  Meta.forallBoundedTelescope type (some ctor.numFields) fun fields _ => do
    let some field := fields[trivial.fieldIdx]? | return .obj
    withReader (fun c => { c with bind := false, depth := c.depth + 1 })
      (toTy (← Meta.inferType field))

/-- The fields of the blocks of a constructor, in order: the pointers, then the
word-sized scalars, then the other scalars by offset (see [make_block] in
lcnf_to_flambda.ml). -/
partial def ctorFields (ctor : ConstructorVal) (entry : TypeEntry) : TyM (Array Ty) := do
  let layout ← getCtorLayout ctor.name
  let arity := ctor.numParams + ctor.numFields
  Meta.forallBoundedTelescope ctor.type (some arity) fun xs _ => do
    let vars := (xs.zip entry.vars).toList.filterMap fun (p, v) => v.map (p.fvarId!, ·)
    let mut objects := #[]
    let mut usizes := #[]
    let mut scalars := #[]
    for i in [0:ctor.numFields] do
      let some x := xs[ctor.numParams + i]? | continue
      let ty ← withReader (fun c => { c with vars, bind := false, expand := true })
        (toTy (← Meta.inferType x))
      let ty := if ty.isErased then .obj else ty
      match layout.fieldInfo[i]? with
      | some (.object index _) => objects := objects.push (index, ty)
      | some (.usize index) => usizes := usizes.push (index, .con "nativeint_u" [])
      | some (.scalar _ offset type) => scalars := scalars.push (offset, scalarTy type)
      | _ => pure ()
    let sorted (fields : Array (Nat × Ty)) := fields.qsort (·.1 < ·.1) |>.map (·.2)
    return sorted objects ++ sorted usizes ++ sorted scalars

/-- The right-hand side of the declaration of a variant or record type. -/
partial def dataBody (info : InductiveVal) (entry : TypeEntry) : TyM String := do
  let env ← getEnv
  let mut ctors := #[]
  for c in info.ctors do
    let some (.ctorInfo ctor) := env.find? c | continue
    ctors := ctors.push (ctor, ← ctorFields ctor entry)
  let isFloat (ty : Ty) := ty.print 0 == "float#"
  match ctors with
  | #[] => return " |"
  | #[(ctor, tys)] =>
    -- OxCaml would store a record of floats differently.
    if isStructure env info.name && !tys.isEmpty && !tys.all isFloat then
      let layout ← getCtorLayout ctor.name
      let names := getStructureFields env info.name
      let mut fields := #[]
      for h : i in [0:layout.fieldInfo.size] do
        let key ← match layout.fieldInfo[i] with
          | .object index _ => pure index
          | .usize index => pure index
          | .scalar _ offset _ =>
            pure (layout.ctorInfo.size + layout.ctorInfo.usize + offset)
          | _ => continue
        fields := fields.push (key, names[i]?.getD (.mkSimple s!"field{i}"))
      let mut out := " {"
      let mut used : Array String := #[]
      for (_, field) in fields.qsort (·.1 < ·.1), ty in tys do
        let name := fresh used.contains (lowerIdent keywords field)
        used := used.push name
        out := out ++ s!"\n  {name} : {ty.print 0};"
      return out ++ "\n}"
  | _ => pure ()
  let mut out := ""
  for (ctor, tys) in ctors do
    let name ← ctorName entry.name ctor.name
    out := out ++ s!"\n  | {name}"
    if !tys.isEmpty then
      out := out ++ " of " ++ " * ".intercalate (tys.toList.map (·.print 2))
  return out

end

/-- Makes the type of a declaration agree with its parameters in LCNF, which
are what its closure really takes. -/
def fixParams (ty : Ty) (ps : List (Param .impure)) : Option Ty :=
  match ps, ty with
  | [], ty => some ty
  | p :: ps, .arrow dom cod =>
    let dom :=
      if p.type.isErased then .erased
      else if p.type.isVoid then .void
      else if dom.isErased then .obj
      else dom
    (fixParams cod ps).map (.arrow dom ·)
  | _ :: _, _ => none

/-- The type of the value in the module block for a declaration, given the
translation of its Lean type. -/
def valTy (ty : Ty) (d : Decl .impure) : Ty :=
  match fixParams ty d.params.toList with
  | some ty => ty
  | none => d.params.foldr (fun _ ty => .arrow .obj ty) .obj

/-- Whether a name is in the namespace of an instance, like the functions that
deriving handlers define. -/
def isInstanceAux (env : Environment) : Name → Bool
  | .str p _ | .num p _ => Meta.isInstanceCore env p || isInstanceAux env p
  | .anonymous => false

/-- Whether a declaration is something the user defined, as opposed to an
auxiliary declaration made by Lean. -/
def isUserDecl (n : Name) : CoreM Bool := do
  let env ← getEnv
  if n.isInternal || isPrivateName n || isInstanceAux env n then return false
  if isAuxRecursor env n || isNoConfusion env n || isRecCore env n then return false
  if Meta.isMatcherCore env n then return false
  match env.find? n with
  | some (.defnInfo _) | some (.opaqueInfo _) => pure ()
  | _ => return false
  if (← findDeclarationRanges? n).isNone then return false
  let some d ← getMonoDecl? n | return false
  return d.value matches .code _

def mliComment (n : Name) : String :=
  let s := n.toString (escape := false)
  String.ofList (s.toList.map fun c => if c == '"' || c == '*' then '?' else c)

/-- The parameter types and the result type of a function type. -/
def Ty.spine : Ty → List Ty
  | .arrow a b => a :: b.spine
  | ty => [ty]

def valDecl (name : String) (ty : Ty) : String :=
  let line := s!"val {name} : {ty.print 0}"
  if line.length ≤ 80 then line
  else s!"val {name} :\n  " ++ " ->\n  ".intercalate (ty.spine.map (·.print 1))

def writeMli (modName : Name) (out : System.FilePath) (state : MliState)
    (vals : Array (Name × Ty)) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn s!"(* The Lean module {mliComment modName}, as exported by LcnfExport.lean. *)"
  let mut keyword := "type"
  for d in state.datas do
    h.putStrLn s!"\n{keyword} {d}"
    keyword := "and"
  for d in state.aliases do h.putStrLn s!"\n{d}"
  let mut used : Std.HashSet String := {}
  for (n, ty) in vals do
    let name := fresh used.contains (lowerIdent keywords n)
    used := used.insert name
    h.putStrLn s!"\n(* {mliComment n} *)\n{valDecl name ty}"
  h.flush

/-- Exports one module. Returns the modules that it refers to. -/
def exportModule (modName : Name) (out : System.FilePath) : CoreM (Array Name) := do
  -- Auxiliary declarations made while lowering are shared by content; those
  -- made for another module are not available to this one.
  modifyEnv fun env => auxDeclCacheExt.toEnvExtension.setState env ([], {})
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError "module {modName} is not loaded"
  let mut candidates := #[]
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx then
      if ← isUserDecl n then candidates := candidates.push n
  candidates := candidates.qsort Name.lt
  -- The roots are the declarations that get a field in the module block: the
  -- user's declarations that are values, except for instances whose types
  -- cannot be described.
  let mut roots := #[]
  let mut types : NameMap Ty := {}
  let mut mliState : MliState := {}
  -- Every inductive type of the module is declared, named in a fixed order, so
  -- that the interfaces of other units can refer to them.
  let declare : TyM Unit := do
    let declared ← declaredTypes modIdx
    let entries ← declared.mapM fun (n, info) => registerType n info
    for (_, info) in declared, entry in entries do
      let body ← dataBody info entry
      modify fun s => { s with datas := s.datas.push s!"{typeParams entry.vars}{entry.name} ={body}" }
  let ((), mliState') ← (declare.run { modIdx } |>.run mliState).run'
  mliState := mliState'
  for n in candidates do
    let some info := env.find? n | continue
    let act := (toTy info.type).run { modIdx, bind := true } |>.run mliState
    let (ty, mliState') ← act.run'
    if ty.isErased || (Meta.isInstanceCore env n && ty.hasObj) then continue
    mliState := mliState'
    roots := roots.push n
    types := types.insert n ty
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn s!"(lcnf 3 {qname modName})"
  -- What [initialize] declares, in source order: constants, and actions run
  -- only for their effects.
  let mut located := #[]
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx then
      let isAction := isIOUnitInitFn env n || isIOUnitBuiltinInitFn env n
      if isAction || (← initFn? n).isSome then
        let line := (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
        located := located.push (line, n, isAction)
  let initialisers := located.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && Name.lt a.2.1 b.2.1))
    |>.map (·.2)
  let actions := initialisers.filterMap fun (n, isAction) => if isAction then some n else none
  -- Every declaration of the module is compiled, since other modules may
  -- refer to any of them.
  let own := (monoExt.getModuleIREntries env modIdx ++ monoExt.getModuleEntries env modIdx).map
    (·.name)
  let mut vals := #[]
  let mut todo := own.reverse ++ actions.reverse ++ roots.reverse
  let mut done : NameSet := {}
  let mut used : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    if let some unit ← importedFrom? modIdx n then
      if let some idx := env.getModuleIdxFor? n then
        used := used.insert env.header.moduleNames[idx]!
      done := done.insert n
      match ← (importDecl n unit).run' {} with
      | some s => h.putStr s
      | none => h.putStrLn s!"(missing {qname n})"
      continue
    let n := baseName n
    if done.contains n then continue
    done := done.insert n
    match ← getMonoDecl? n with
    | some d =>
      let act : M (Array (Decl .impure × String)) := do
        (← lower d).mapM fun d' =>
          return (d', ← decl (types.contains d'.name) d')
      let (ds, _) ← act.run {}
      for (d', s) in ds do
        done := done.insert d'.name
        h.putStr s
        if let some ty := types.get? d'.name then
          vals := vals.push (d'.name, valTy ty d')
        match ← if d'.params.isEmpty then initFn? d'.name else pure none with
        | some f => todo := todo.push f
        | none =>
          if let .code c := d'.value then todo := todo ++ deps c #[]
    | none => h.putStrLn s!"(missing {qname n})"
  -- An action is presented as a constant holding its (unit) result.
  for n in actions do
    h.putStrLn s!"(decl {qname (n ++ `_run)} dep () \"tobj\" {← declLoc n} \
      default\n(init {qname n}))"
  let order := initialisers.map fun (n, isAction) => qname (if isAction then n ++ `_run else n)
  h.putStrLn s!"(init-order {" ".intercalate order.toList})"
  h.flush
  writeMli modName (out.withExtension "mli") mliState vals
  for idx in mliState.foreignModules do
    used := used.insert env.header.moduleNames[idx]!
  return used.toArray

/-- Exports the given modules and every module they refer to, transitively,
into a directory, as [UNIT.lcnf] and [UNIT.mli]; a module is skipped when
[UNIT.deps], which lists the modules it refers to, is already there. Returns
the units needed, in an order in which they can be compiled and linked. -/
partial def exportClosure (dir : System.FilePath) (roots : List Name) :
    CoreM (Array String) := do
  let rec visit (m : Name) : StateT (NameSet × Array String) CoreM Unit := do
    if (← get).1.contains m then return
    modify fun (seen, order) => (seen.insert m, order)
    let unit := unitName m
    let deps := dir / s!"{unit}.deps"
    let used ←
      if ← deps.pathExists then
        pure ((← IO.FS.lines deps).map String.toName)
      else
        let used ← exportModule m (dir / s!"{unit}.lcnf")
        IO.FS.writeFile deps ("\n".intercalate (used.map toString).toList ++ "\n")
        pure used
    for d in used do
      if !d.isAnonymous then visit d
    modify fun (seen, order) => (seen, order.push unit)
  let ((), (_, order)) ← (roots.forM visit).run ({}, #[])
  return order

end LcnfExport

unsafe def main (args : List String) : IO UInt32 := do
  let (closure, modNames, out) ←
    match args with
    | "--closure" :: dir :: mods => pure (true, mods, dir)
    | [modName, out] => pure (false, [modName], out)
    | _ =>
      IO.eprintln "usage: LcnfExport MODULE OUTPUT\n       LcnfExport --closure DIR MODULE..."
      return 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let modNames := modNames.map String.toName
  let imports := modNames.toArray.map fun m => { module := m : Import }
  let env ← importModules (imports.push { module := `Lean }) {} (loadExts := true)
  let ctx : Core.Context :=
    { fileName := "<lcnf-export>", fileMap := default, maxHeartbeats := 0 }
  let act : CoreM Unit :=
    if closure then do
      let order ← LcnfExport.exportClosure out modNames
      IO.FS.writeFile (System.FilePath.mk out / "ORDER")
        ("\n".intercalate order.toList ++ "\n")
    else do
      let _ ← LcnfExport.exportModule modNames.head! out
  match ← (act.run ctx { env }).toBaseIO with
  | .ok _ => return 0
  | .error e =>
    IO.eprintln (← e.toMessageData.toString)
    return 1
