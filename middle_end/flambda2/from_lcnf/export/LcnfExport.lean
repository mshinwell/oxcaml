/-
                                OxCaml
                             Jane Street

                          Apache License 2.0

  Copyright (c) 2026 Jane Street Group LLC
  opensource-contacts@janestreet.com

  Parts of this file are derived from Lean 4, which is
  Copyright (c) Microsoft Corporation, Lean FRO, LLC, Amazon.com, Inc. or its
  affiliates, and other contributors, and is released under the Apache
  License, Version 2.0. Those parts have been modified.

  Licensed under the Apache License, Version 2.0 (the "License"); you may
  not use this file except in compliance with the License. You may obtain a
  copy of the License in the file LICENSE in this directory, or at

      http://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
  WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
  License for the specific language governing permissions and limitations
  under the License.
-/

/-
Dumps the code of a Lean module, and everything it depends on, as
s-expressions for [ocamlopt] to translate into Flambda 2.

The code is taken from the end of the mono phase of the Lean compiler (so
after lambda lifting) and then put through Lean's own [toImpure] and
[explicitBoxing] passes, so that constructor layouts and boxing are decided
by Lean; no reference counting has been inserted at that point.

The file ends with a table of the inductive types whose constructors the code
mentions: the constructors of each, in Lean's order, with Lean's layouts. Code
refers to constructors by name; how they are numbered at run time is decided
by the translator.

An OxCaml interface for the module is written alongside (see
LcnfInterface.lean): it has one value for each declaration marked [root], in
the order they appear in the output.

Usage: lean --run LcnfExport.lean MODULE OUTPUT.lcnf
(with LEAN_PATH giving the directories of MODULE.olean and
LcnfInterface.olean; this also writes OUTPUT.mli)
-/
import LcnfInterface
import Lean
open Lean Compiler LCNF
open LcnfInterface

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
  /-- The types of the arguments of [getObjTagNat], by the variable bound to
  the result, recorded from the mono code. -/
  ctorIdxTypes : Std.HashMap FVarId Name := {}
  /-- The inductive types mentioned by the code printed so far. -/
  inductives : NameSet := {}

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

def mention (typeName : Name) : M Unit :=
  modify fun s => { s with inductives := s.inductives.insert typeName }

/-- The inductive type of a constructor. The objects that hold the fields
which do not fit into a constructor object have the name of a constructor
that does not exist. -/
def ctorType? (ctorName : Name) : CoreM (Option Name) := do
  let some (.ctorInfo info) := (← getEnv).find? ctorName | return none
  return some info.induct

def ctorRef (i : CtorInfo) : M String := do
  if let some typeName ← ctorType? i.name then mention typeName
  return qname i.name

/-- The constructor of a structure being projected from, when the mono code
says which structure that is. -/
def projCtor (x : FVarId) : M String := do
  let some typeName := (← get).projTypes[x]? | return ""
  let some (.inductInfo info) := (← getEnv).find? typeName | return ""
  let [c] := info.ctors | return ""
  mention typeName
  return s!" {qname c}"

/-- The entry of an inductive type in the table: its constructors in Lean's
order, each with its index, the sizes of its object (pointer fields,
word-sized scalars, bytes of other scalars) and the byte offsets and types of
those other scalars. Nothing for a type whose layouts Lean does not have. -/
def inductiveDecl (typeName : Name) : CoreM String := do
  let some (.inductInfo info) := (← getEnv).find? typeName | return ""
  try
    let mut out := s!"(inductive {qname typeName}"
    for c in info.ctors do
      let ⟨i, fields⟩ ← getCtorLayout c
      let mut scalars := ""
      for f in fields do
        if let .scalar _ offset type := f then
          scalars := scalars ++ s!" ({offset} {tyStr type})"
      out := out ++ s!"\n(ctor {qname i.name} {i.cidx} {i.size} {i.usize} \
        {i.ssize} (scalars{scalars}))"
    return out ++ ")\n"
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
  | .ctor i xs _ => do
    match ← ctorType? i.name with
    | some typeName =>
      mention typeName
      return s!"(mk {qname i.name}{← args xs})"
    | none => return s!"(object {i.cidx}{← args xs})"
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
  | .let d k => do
    let v ← value d.value
    -- A call that computes the constructor index of its argument says so.
    let v ←
      match (← get).ctorIdxTypes[d.fvarId]?, d.value with
      | some typeName, .fap _ #[_, .fvar x] _ =>
        mention typeName
        pure s!"(ctoridx {qname typeName} {← fv x} {v})"
      | _, _ => pure v
    return s!"(let {← binder d.fvarId d.binderName d.type} {v}\n{← code k})"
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
      | .ctorAlt i _ _ => ctorType? i.name
      | _ => return none
    let type ←
      match fromAlts <|> (← get).casesTypes[c.discr]? with
      | some typeName =>
        mention typeName
        pure s!" {qname typeName}"
      | none => pure ""
    let mut alts := ""
    for a in c.alts do
      match a with
      | .ctorAlt i k _ => alts := alts ++ s!"\n(alt {← ctorRef i} {← code k})"
      | .default k => alts := alts ++ s!"\n(default {← code k})"
      | .alt .. => alts := alts ++ "\n(unsupported)"
    return s!"(cases {← fv c.discr}{type}{alts})"
  | .return x => return s!"(ret {← fv x})"
  | .unreach _ => pure "(unreach)"
  | .uset x i y k _ => return s!"(uset {← fv x} {i} {← fv y}\n{← code k})"
  | .sset x n off y ty k _ =>
    return s!"(sset {← fv x} {n} {off} {← fv y} {tyStr ty}\n{← code k})"
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun .. =>
    pure "(unsupported)"

/-- The type whose constructor index a mono value computes: Lean implements
[T.ctorIdx] as [getObjTagNat], the tag of the object, and inlines it. The type
is that of the argument. Types implemented by the runtime are left to it. -/
def ctorIdxType? (types : Std.HashMap FVarId Expr) :
    LetValue .pure → Option Name
  | .const ``getObjTagNat _ #[_, .fvar x] _ =>
    match (types[x]?.map (·.getAppFn) : Option Expr) with
    | some (.const typeName _) =>
      if isRuntimeBuiltinType typeName then none else some typeName
    | _ => none
  | _ => none

/-- Records what the mono code says that the lowered code no longer does.
[types] has the types of the variables in scope. -/
partial def collect (types : Std.HashMap FVarId Expr) (c : Code .pure) :
    M Unit := do
  let addParams (ps : Array (Param .pure)) :=
    ps.foldl (init := types) fun types p => types.insert p.fvarId p.type
  match c with
  | .let d k =>
    if let .proj typeName _ x := d.value then
      modify fun s => { s with projTypes := s.projTypes.insert x typeName }
    if let some typeName := ctorIdxType? types d.value then
      modify fun s =>
        { s with ctorIdxTypes := s.ctorIdxTypes.insert d.fvarId typeName }
    collect (types.insert d.fvarId d.type) k
  | .jp d k | .fun d k _ =>
    collect (addParams d.params) d.value
    collect types k
  | .cases cs =>
    modify fun s =>
      { s with casesTypes := s.casesTypes.insert cs.discr cs.typeName }
    for a in cs.alts do
      match a with
      | .alt _ ps k _ => collect (addParams ps) k
      | .default k | .ctorAlt _ k _ => collect types k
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

/-- Where an initialiser comes in its module: the line of its declaration and
0, or, for one the compiler derived from a declaration (such as the action
registering the documentation of a [builtin_initialize]), the line of that
declaration and 1. -/
partial def initLine (n : Name) (derived : Nat := 0) : CoreM (Nat × Nat) := do
  if n.isAnonymous then return (0, derived)
  let ranges? ← match ← findDeclarationRanges? n with
    | some ranges => pure (some ranges)
    | none => findDeclarationRanges? (privateToUserName n)
  match ranges? with
  | some ranges => return (ranges.range.pos.line, derived)
  | none => initLine (parentName n) 1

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
    match init, d.value with
    | some f, _ => pure s!"(init {qname f})"
    | none, .code c => pure s!"(code\n{← code c})"
    | none, .extern data => pure (externName data)
  return s!"(decl {qname d.name} {if isRoot then "root" else "dep"} \
    ({← params d.params}) {tyStr d.type} {← declLoc d.name} \
    {inlineAttrStr d.inlineAttr?}\n{body})\n"

/-- Lowers one mono declaration; may yield auxiliary declarations too. -/
def lower (d : Decl .pure) : M (Array (Decl .impure)) := do
  -- The declaration was loaded with the variable identifiers it was compiled
  -- with, which the ones made by the passes below could clash with.
  let d ← d.internalize.run (phase := .mono)
  if let .code c := d.value then
    collect (d.params.foldl (fun types p => types.insert p.fvarId p.type) {}) c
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

/-- The unit that provides a declaration, when it is not compiled with the
current module. -/
def importedFrom? (current : ModuleIdx) (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  if idx == current then return none
  let some modName := env.header.moduleNames[idx]? | return none
  -- A function of the runtime is called directly from every unit. A constant
  -- that an [initialize] action computes also has no code, but belongs to its
  -- module.
  let base := match n with
    | .str p "_boxed" => p
    | _ => n
  if let some d ← getMonoDecl? base then
    if d.value matches .extern .. && (← initFn? base).isNone then return none
  return some (unitName modName)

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

/-- Exports one module. Returns the modules that it refers to. -/
def exportModule (modName : Name) (out : System.FilePath) : CoreM (Array Name) := do
  -- Auxiliary declarations made while lowering are shared by content; those
  -- made for another module are not available to this one.
  modifyEnv fun env => auxDeclCacheExt.toEnvExtension.setState env ([], {})
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError "module {modName} is not loaded"
  let (roots, mliState) ← selectRoots modIdx
  let types : NameMap Ty := roots.foldl (fun m (n, ty) => m.insert n ty) {}
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn s!"(lcnf 4 {qname modName})"
  -- What [initialize] declares, in source order: constants, and actions run
  -- only for their effects.
  let mut located := #[]
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx then
      let isAction := isIOUnitInitFn env n || isIOUnitBuiltinInitFn env n
      if isAction || (← initFn? n).isSome then
        let (line, derived) ← initLine n
        located := located.push ((line, derived), n, isAction)
  let before (a b : (Nat × Nat) × Name × Bool) : Bool :=
    let (line, derived) := a.1
    let (line', derived') := b.1
    line < line' || (line == line' && (derived < derived'
      || (derived == derived' && Name.lt a.2.1 b.2.1)))
  let initialisers := located.qsort before |>.map (·.2)
  let actions := initialisers.filterMap fun (n, isAction) => if isAction then some n else none
  -- Every declaration of the module is compiled, since other modules may
  -- refer to any of them.
  let own := (monoExt.getModuleIREntries env modIdx ++ monoExt.getModuleEntries env modIdx).map
    (·.name)
  let mut vals := #[]
  let mut todo := own.reverse ++ actions.reverse ++ roots.reverse.map (·.1)
  let mut done : NameSet := {}
  let mut used : NameSet := {}
  let mut inductives : NameSet := {}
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
      let (ds, state) ← act.run { inductives }
      inductives := state.inductives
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
  for typeName in inductives.toArray.qsort Name.lt do
    h.putStr (← inductiveDecl typeName)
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
