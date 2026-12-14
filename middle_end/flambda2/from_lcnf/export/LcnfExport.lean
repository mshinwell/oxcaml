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

Usage: lean --run LcnfExport.lean MODULE OUTPUT.lcnf
(with LEAN_PATH giving the directory of MODULE's .olean file)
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
  | .oproj i x _ => return s!"(oproj {i} {← fv x})"
  | .uproj i x _ => return s!"(uproj {i} {← fv x})"
  | .sproj n off x _ => return s!"(sproj {n} {off} {← fv x})"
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
    let ctors ←
      match (← get).casesTypes[c.discr]? with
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
  | .let _ k => collectCases k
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

def decl (isRoot : Bool) (d : Decl .impure) : M String := do
  let body ←
    match d.value with
    | .code c => pure s!"(code\n{← code c})"
    | .extern data => pure (externName data)
  return s!"(decl {qname d.name} {if isRoot then "root" else "dep"} \
    ({← params d.params}) {tyStr d.type}\n{body})\n"

/-- Lowers one mono declaration; may yield auxiliary declarations too. -/
def lower (d : Decl .pure) : M (Array (Decl .impure)) := do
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

def baseName (n : Name) : Name :=
  match n with
  | .str p "_boxed" => p
  | _ => n

def exportModule (modName : Name) (out : System.FilePath) : CoreM Unit := do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError "module {modName} is not loaded"
  let mut roots := #[]
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some modIdx then
      if (← getMonoDecl? n).isSome then roots := roots.push n
  roots := roots.qsort Name.lt
  let rootSet : NameSet := roots.foldl (init := {}) NameSet.insert
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn s!"(lcnf 2 {qname modName})"
  let mut todo := roots.reverse
  let mut done : NameSet := {}
  while !todo.isEmpty do
    let n := baseName todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    match ← getMonoDecl? n with
    | some d =>
      let act : M (Array (Decl .impure × String)) := do
        (← lower d).mapM fun d' =>
          return (d', ← decl (rootSet.contains d'.name) d')
      let (ds, _) ← act.run {}
      for (d', s) in ds do
        done := done.insert d'.name
        h.putStr s
        if let .code c := d'.value then
          todo := todo ++ deps c #[]
    | none => h.putStrLn s!"(missing {qname n})"
  h.flush

end LcnfExport

unsafe def main (args : List String) : IO UInt32 := do
  let [modName, out] := args
    | IO.eprintln "usage: LcnfExport MODULE OUTPUT"; return 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let modName := modName.toName
  let env ← importModules #[{ module := modName }, { module := `Lean }] {}
    (loadExts := true)
  let ctx : Core.Context := { fileName := "<lcnf-export>", fileMap := default }
  let act := LcnfExport.exportModule modName out
  match ← (act.run ctx { env }).toBaseIO with
  | .ok _ => return 0
  | .error e =>
    IO.eprintln (← e.toMessageData.toString)
    return 1
