(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* The check of the regions of one term, with a certificate, and what it gives.

   This file is to be reviewed: all of it. It adds nothing to the machine of
   regions (FlambdaRegionsSpec.v). The README.md of middle_end/flambda2/rocq/
   explains the terms step, exit, behaviour and refinement.

   The validation compares the terms before and after Simplify with their
   regions dropped (FlambdaRegionsSpec.erase). [region_check] tests the
   regions of the term after on its own. Its certificate is guessed by an
   analysis that is not trusted, and need only make the check pass. Of this
   file, only the types of a certificate and four functions on lists of
   regions are extracted, for the check of FlambdaRegionsEndsSpec.v.

   Where the machine keeps a value longer than the program does, the check
   follows the machine: at an application with too many arguments of a
   function that is not known, whose helper in the backend begins and ends a
   region of its own, and at a partial application of such a function, whose
   closure the program may allocate locally and the machine never does.

   The three statements are about runs on the machine of regions from the
   first state of a term ([initial_region_state]):
   - [region_check_fault_statement]: under [region_names_fresh], a term that
     passes the check stops without a step only where [step] has none;
   - [checked_after_safe_statement], [checked_exits_agree_statement]: under
     premises that include [regions_add_no_fault] and a refinement with
     regions dropped, the term after never stops without a step, and each
     exit of the term before is an exit of the term after.
   FlambdaRegionsCheckProofs.v proves them. FlambdaRegionsCheckSoundSpec.v
   states that the check implies [regions_add_no_fault] under
   [region_names_fresh] and [erasable]. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaPrimitive
  FlambdaTermLanguage FlambdaCode FlambdaContainerTypesSpec FlambdaValueSpec
  FlambdaSemanticsSpec
  FlambdaRegionsSpec FlambdaRegionsErasureSpec.
Import ListNotations.

(* ======================================================================== *)
(* Lifetimes                                                                *)
(* ======================================================================== *)

(* How long the value of a variable lives: for ever (nothing local is
   reachable from it), while the code that was given it runs, while a region
   is open, or not at all: the variable may not be evaluated. *)
Inductive lifetime : Type :=
  | Forever
  | Of_caller
  | Of_region (r : variable)
  | Gone.

Definition is_forever (l : lifetime) : bool :=
  match l with
  | Forever => true
  | Of_caller | Of_region _ | Gone => false
  end.

(* The open regions down to [r], [r] included; all of them if [r] is
   not open. *)
Fixpoint down_to (r : variable) (open : list variable) : list variable :=
  match open with
  | [] => []
  | x :: open => if Pos.eqb x r then [x] else x :: down_to r open
  end.

(* The open regions below [r]; none if [r] is not open. *)
Fixpoint regions_below (r : variable) (open : list variable)
    : list variable :=
  match open with
  | [] => []
  | x :: open => if Pos.eqb x r then open else regions_below r open
  end.

(* Whether [xs] appears in [ys] in the same order, perhaps with other
   elements between. *)
Fixpoint in_order (xs ys : list variable) : bool :=
  match ys with
  | [] => match xs with [] => true | _ :: _ => false end
  | y :: ys' =>
    match xs with
    | [] => true
    | x :: xs' => if Pos.eqb x y then in_order xs' ys' else in_order xs ys'
    end
  end.

(* Of two lifetimes, the one that ends first. Of two open regions it is the
   newer; if one of two regions is not open, it is [Gone]. *)
Definition shorter (open : list variable) (a b : lifetime) : lifetime :=
  match a, b with
  | Gone, _ | _, Gone => Gone
  | Forever, l | l, Forever => l
  | Of_caller, l | l, Of_caller => l
  | Of_region r, Of_region r' =>
    if among r open && among r' open
    then if among r (down_to r' open) then a else b
    else Gone
  end.

(* ======================================================================== *)
(* The certificate                                                          *)
(* ======================================================================== *)

(* The entry of a handler: the regions open when it is entered, newest first,
   by the names that the handler has for them (a region parameter, or a
   region open where it is bound), and the lifetime of each parameter. *)
Record handler_entry : Type := Handler_entry {
  he_open : list variable;
  he_params : list lifetime
}.

(* The entry of code: for each parameter, whether it may be given a local
   value; whether a closure of the code may be local; and whether the code
   may return a local value. *)
Record code_entry : Type := Code_entry {
  ce_params_local : list bool;
  ce_closure_local : bool;
  ce_returns_local : bool
}.

(* A certificate: the entries of handlers and of code. A handler with no
   entry is one that nothing may jump to. *)
Record certificate : Type := Certificate {
  cert_handlers : list (continuation * handler_entry);
  cert_code : list (code_id * code_entry);
  (* Whether a callee that is not known may be given a local value. *)
  cert_indirect_local : bool;
  (* Whether a callee that is not known may return a local value. *)
  cert_unknown_returns_local : bool;
  (* Whether a partial application may keep a local value. If not, the
     check refuses a call that could make one that does. *)
  cert_partial_local : bool
}.

(* ======================================================================== *)
(* The state of the check                                                   *)
(* ======================================================================== *)

(* A continuation in scope: a handler with its entry, a handler with no entry,
   the return continuation of the code, with whether the code may return a
   local value, or its exception continuation. Others are ways out. *)
Inductive cont_entry : Type :=
  | To_handler (params : list variable) (kinds : list flambda_kind)
      (entry : handler_entry)
  | Unreachable
  | To_return (may_be_local : bool)
  | To_raise.

(* The state of the check: the lifetime of each variable; the regions that
   are open and have a name, newest first; every region variable in scope,
   open or not, none of which may be bound again; the continuations; and how
   long what is read from the value of each variable lives ([cs_contents]).
   That is the lifetime of the variable, except for a cell that the check saw
   made: there it is the shortest lifetime of what the cell was made with. No
   store shortens it, as the check asks that what is stored lives for ever
   (decision D54). *)
Record check_state : Type := Check_state {
  cs_env : list (variable * lifetime);
  cs_open : list variable;
  cs_regions : list variable;
  cs_conts : list (continuation * cont_entry);
  cs_contents : list (variable * lifetime)
}.

(* Binds [x] with the lifetime [l], and [contents] as the lifetime of what
   is read from its value. *)
Definition bind_lifetimes (x : variable) (l contents : lifetime)
    (cs : check_state) : check_state :=
  Check_state ((x, l) :: cs_env cs) (cs_open cs) (cs_regions cs) (cs_conts cs)
    ((x, contents) :: cs_contents cs).

(* Binds [x] with the lifetime [l], which is also the lifetime of what is
   read from its value. *)
Definition bind_lifetime (x : variable) (l : lifetime) (cs : check_state)
    : check_state :=
  bind_lifetimes x l l cs.

(* Whether [x] may be bound: it is not the variable of a region. *)
Definition not_a_region (cs : check_state) (x : variable) : bool :=
  negb (among x (cs_regions cs)).

Definition lifetime_of (cs : check_state) (s : simple) : lifetime :=
  match s with
  | Var x =>
    match lookup x (cs_env cs) with
    | Some l => l
    | None => Gone
    end
  | Symbol _ | Const _ => Forever
  end.

(* How long what is read from the value of a simple lives. *)
Definition contents_of (cs : check_state) (s : simple) : lifetime :=
  match s with
  | Var x =>
    match lookup x (cs_contents cs) with
    | Some l => l
    | None => Gone
    end
  | Symbol _ | Const _ => Forever
  end.

(* Whether a value of lifetime [l] may be evaluated (decision D45). *)
Definition lifetime_usable (cs : check_state) (l : lifetime) : bool :=
  match l with
  | Forever | Of_caller => true
  | Of_region r => among r (cs_open cs)
  | Gone => false
  end.

Definition check_usable (cs : check_state) (s : simple) : bool :=
  lifetime_usable cs (lifetime_of cs s).

(* The lifetime of a local allocation. It goes in the newest frame, whatever
   region it names (decision D44), so it lives as long as the newest open
   region that has a name, or, with none, as long as the code. *)
Definition newest_lifetime (cs : check_state) : lifetime :=
  match cs_open cs with
  | r :: _ => Of_region r
  | [] => Of_caller
  end.

Definition shortest (cs : check_state) (ls : list lifetime) : lifetime :=
  fold_right (shorter (cs_open cs)) Forever ls.

(* The lifetime of what a [Let] that does not allocate binds. A field or an
   element loaded as an immediate lives for ever; another field or element
   lives as long as what is read from its block or array ([contents_of]).
   [Opaque_identity], and a load with other arguments, take the shortest
   lifetime of their arguments. Any other primitive gives a value that lives
   for ever. *)
Definition named_lifetime (cs : check_state) (defining_expr : named)
    : lifetime :=
  match defining_expr with
  | Simple s => lifetime_of cs s
  | Prim (Unary (Block_load (Block_access_values _ _ Immediate) _ _)) _ =>
    Forever
  | Prim (Binary (Array_load _ Load_immediates _)) _ => Forever
  | Prim (Unary (Block_load _ _ _)) [block] => contents_of cs block
  | Prim (Binary (Array_load _ _ _)) [array; _] => contents_of cs array
  | Prim (Unary (Block_load _ _ _ | Opaque_identity _)) args
  | Prim (Binary (Array_load _ _ _)) args =>
    shortest cs (map (lifetime_of cs) args)
  | Prim _ _ => Forever
  | Project_value_slot _ closure
  | Project_value_slot_from _ _ closure
  | Project_function_slot _ _ closure =>
    lifetime_of cs closure
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    shortest cs (map (fun '(_, s) => lifetime_of cs s) value_slots)
  end.

(* How long what is read from the value that such a [Let] binds lives: for a
   simple, as long as what is read from the simple; otherwise, as long as
   the value. *)
Definition named_contents (cs : check_state) (defining_expr : named)
    : lifetime :=
  match defining_expr with
  | Simple s => contents_of cs s
  | _ => named_lifetime cs defining_expr
  end.

(* ======================================================================== *)
(* A jump                                                                   *)
(* ======================================================================== *)

(* The regions given at the region parameters, paired with them; each must
   be the variable of an open region. *)
Fixpoint region_args (cs : check_state) (params : list variable)
    (kinds : list flambda_kind) (args : list (option simple * lifetime))
    : option (list (variable * variable)) :=
  match params, kinds, args with
  | [], [], [] => Some []
  | p :: params, kind :: kinds, (s, _) :: args =>
    let* rest := region_args cs params kinds args in
    if kind_eqb kind Region
    then
      match s with
      | Some (Var r) =>
        if among r (cs_open cs) then Some ((p, r) :: rest) else None
      | _ => None
      end
    else Some rest
  | _, _, _ => None
  end.

Definition region_at_jump (given : list (variable * variable)) (r : variable)
    : variable :=
  match lookup r given with
  | Some r' => r'
  | None => r
  end.

(* The nearest region of [named] at or below [r] among the regions [open].
   Only the end of a region at or below a frame pops the frame, so once only
   the regions of [named] can be ended by name, a value in [r] lives as long
   as that region. [None] if [r] is not open; [Some None] if no region of
   [named] is at or below [r], and the value lives as long as the code. *)
Definition nearest_named (named open : list variable) (r : variable)
    : option (option variable) :=
  if among r open
  then Some (find (fun x => among x named) (r :: regions_below r open))
  else None.

(* Whether a value of lifetime [given], at a jump from where [open] are open
   to a handler entered with [named] of them, lives as long as the lifetime
   [wanted] that the handler gives its parameter, in the names of the jump. *)
Definition outlives (named open : list variable) (given wanted : lifetime)
    : bool :=
  match given, wanted with
  | _, Gone => true
  | Forever, _ => true
  | Gone, _ => false
  | (Of_caller | Of_region _), Forever => false
  | Of_caller, Of_caller => true
  | Of_caller, Of_region r' => among r' named
  | Of_region r, Of_caller =>
    match nearest_named named open r with
    | Some None => true
    | Some (Some _) | None => false
    end
  | Of_region r, Of_region r' =>
    among r' named
    && match nearest_named named open r with
       | Some None => true
       | Some (Some n) => among r' (down_to n open)
       | None => false
       end
  end.

Definition lifetime_at_jump (given : list (variable * variable))
    (l : lifetime) : lifetime :=
  match l with
  | Of_region r => Of_region (region_at_jump given r)
  | Forever | Of_caller | Gone => l
  end.

(* The arguments at the parameters that are not regions: each may be
   evaluated, and lives as long as its parameter asks. *)
Fixpoint value_args (cs : check_state) (given : list (variable * variable))
    (named : list variable) (kinds : list flambda_kind)
    (args : list (option simple * lifetime)) (wanted : list lifetime)
    : bool :=
  match kinds, args, wanted with
  | [], [], [] => true
  | kind :: kinds, (_, l) :: args, w :: wanted =>
    (kind_eqb kind Region
     || (lifetime_usable cs l
         && outlives named (cs_open cs) l (lifetime_at_jump given w)))
    && value_args cs given named kinds args wanted
  | _, _, _ => false
  end.

(* A jump to [k] with arguments of the given lifetimes; the simple of an
   argument is looked at only at a region parameter. A handler is entered
   with open regions, in their order. A way out of the term takes any value
   that may be evaluated; the return continuation of code, one that lives for
   ever, or, if the code may return a local value, any that may be evaluated;
   its exception continuation, only values that live for ever. Code may
   return or raise with a region that it opened still on the stack (decision
   D48). *)
Definition jump (cs : check_state) (k : continuation)
    (args : list (option simple * lifetime)) : bool :=
  match lookup k (cs_conts cs) with
  | None => forallb (fun '(_, l) => lifetime_usable cs l) args
  | Some Unreachable => false
  | Some (To_return may_be_local) =>
    forallb
      (fun '(_, l) => lifetime_usable cs l && (may_be_local || is_forever l))
      args
  | Some To_raise => forallb (fun '(_, l) => is_forever l) args
  | Some (To_handler params kinds entry) =>
    match region_args cs params kinds args with
    | None => false
    | Some given =>
      let named := map (region_at_jump given) (he_open entry) in
      in_order named (cs_open cs)
      && value_args cs given named kinds args (he_params entry)
    end
  end.

(* What a call returns goes to [k], to each of its parameters if [k] is a
   handler. *)
Definition jump_result (cs : check_state) (k : continuation)
    (result : lifetime) : bool :=
  match lookup k (cs_conts cs) with
  | Some (To_handler params _ _) =>
    jump cs k (map (fun _ => (None, result)) params)
  | _ => jump cs k [(None, result)]
  end.

Definition apply_cont_args (cs : check_state) (ac : apply_cont)
    : list (option simple * lifetime) :=
  map (fun s => (Some s, lifetime_of cs s)) (ac_args ac).

(* ======================================================================== *)
(* A call                                                                   *)
(* ======================================================================== *)

(* The number of arguments of a full call of code: one, the tuple, for
   tupled code. *)
Definition full_arity (c : code) : nat :=
  if code_is_tupled c then 1 else length (code_params_arity c).

Definition max_full_arity (codes : list (code_id * code)) : nat :=
  fold_right (fun '(_, c) n => Nat.max n (full_arity c)) 0 codes.

(* Whether each argument that may be local goes to a parameter that may be
   given one. An argument beyond the parameters goes to the callee that the
   code returns, which is not known. *)
Fixpoint args_fit (indirect_local : bool) (flags : list bool)
    (args : list lifetime) : bool :=
  match args with
  | [] => true
  | l :: args =>
    match flags with
    | [] => (is_forever l || indirect_local) && args_fit indirect_local [] args
    | flag :: flags =>
      (is_forever l || flag) && args_fit indirect_local flags args
    end
  end.

(* The greatest number of arguments of a full call of code whose closures
   may be local. *)
Definition max_local_closure_arity (cert : certificate)
    (codes : list (code_id * code)) : nat :=
  fold_right
    (fun '(id, c) n =>
       match lookup id (cert_code cert) with
       | Some entry =>
         if ce_closure_local entry then Nat.max n (full_arity c) else n
       | None => n
       end)
    0 codes.

(* Whether a call with [count] arguments of a callee that is not known may
   give some code too many arguments, the rest going to what it returns. It
   may if some code takes fewer than [count], or if [count] is two or more and
   some code takes two or more: a partial application of it may lack one. *)
Definition later_call (codes : list (code_id * code)) (count : nat) : bool :=
  existsb (fun '(_, c) => full_arity c <? count) codes
  || ((1 <? max_full_arity codes) && (1 <? count)).

(* The lifetime of what a call with [count] arguments of a callee that is not
   known returns: the callee of an indirect call, or what the full call in
   an application with too many arguments returns. [None] if the certificate
   does not allow the call.

   The call is a chain: a full call of some code with the first arguments,
   then a call of what it returns with the rest, and so on. A link with fewer
   arguments than its callee takes makes a partial application, which keeps
   the callee and the arguments and ends the chain. The first link may do so
   if some code takes more than [count] arguments, a later link if some code
   takes two or more. In a run from a static environment that passes
   [statics_no_partial], every partial application was made by a call, and
   lacks one argument at least.

   A full call returns a value that lives for ever, or, if a callee that is
   not known may return a local value, as long as the newest named region,
   or as long as the code if none is named. A
   partial application lives as long as what it keeps. If no partial
   application may keep a local value, the call is refused where a link
   could make one that does. *)
Definition unknown_call (cert : certificate) (codes : list (code_id * code))
    (cs : check_state) (callee : lifetime) (args : list lifetime)
    (count : nat) : option lifetime :=
  let kept := shortest cs (callee :: args) in
  let unknown :=
    if cert_unknown_returns_local cert then newest_lifetime cs else Forever
  in
  let widest := max_full_arity codes in
  let widest_local := max_local_closure_arity cert codes in
  let later := later_call codes count in
  let may_be_partial := (count <? widest) || (later && (1 <? widest)) in
  if forallb is_forever args || cert_indirect_local cert
  then
    if cert_partial_local cert
    then
      Some
        (if may_be_partial then shorter (cs_open cs) unknown kept
         else unknown)
    else if
      (negb (forallb is_forever args) && may_be_partial)
      || (negb (is_forever callee) && (count <? widest_local))
      || (later && negb (is_forever unknown) && (1 <? widest_local))
    then None
    else Some unknown
  else None.

(* The lifetime of what a call returns, or [None] if the certificate does not
   allow the call. Tupled code is given one tuple, whose fields are its
   parameters. A direct call with fewer arguments than a full call makes a
   partial application; with more, what the full call returns is called with
   the rest. A call with no callee has no closure, and [Forever] stands for
   the lifetime of its callee
   (FlambdaSemanticsCallSpec.shape_of_no_callee_call). *)
Definition call_result (cert : certificate) (codes : list (code_id * code))
    (cs : check_state) (ap : apply_expr) : option lifetime :=
  let callee :=
    match ap_callee ap with
    | Some callee => lifetime_of cs callee
    | None => Forever
    end
  in
  let args := map (lifetime_of cs) (ap_args ap) in
  let count := length (ap_args_arity ap) in
  match ap_call_kind ap with
  | Direct id =>
    let* c := lookup id codes in
    let* entry := lookup id (cert_code cert) in
    let flags :=
      if code_is_tupled c
      then [forallb (fun flag => flag) (ce_params_local entry)]
      else ce_params_local entry
    in
    if args_fit (cert_indirect_local cert) flags args
    then
      if count <? full_arity c
      then
        let kept := shortest cs (callee :: args) in
        if cert_partial_local cert then Some kept
        else if is_forever kept then Some Forever
        else None
      else
        let first :=
          if ce_returns_local entry then newest_lifetime cs else Forever
        in
        if count =? full_arity c then Some first
        else
          unknown_call cert codes cs first (skipn (length flags) args)
            (count - full_arity c)
    else None
  | Indirect_unknown_arity | Indirect_known_arity _ =>
    unknown_call cert codes cs callee args count
  end.

(* The code of the closures that a [Let] makes. *)
Definition closure_code (defining_expr : named) : list code_id :=
  match defining_expr with
  | Set_of_closures code _ => [code]
  | Closure_of_set _ function_decls _ => map snd function_decls
  | _ => []
  end.

Definition closure_may_be_local (cert : certificate) (id : code_id) : bool :=
  match lookup id (cert_code cert) with
  | Some entry => ce_closure_local entry
  | None => false
  end.

(* ======================================================================== *)
(* The check of an expression                                               *)
(* ======================================================================== *)

(* The lifetimes of the parameters of a handler, added to [env]. A region
   parameter may not be evaluated, nor may a parameter whose lifetime is a
   region that the handler is not entered with. *)
Fixpoint bind_entry_params (he_open : list variable) (params : list variable)
    (kinds : list flambda_kind) (wanted : list lifetime)
    (env : list (variable * lifetime)) : list (variable * lifetime) :=
  match params, kinds, wanted with
  | p :: params, kind :: kinds, w :: wanted =>
    let l :=
      if kind_eqb kind Region then Gone
      else
        match w with
        | Of_region r => if among r he_open then w else Gone
        | Forever | Of_caller | Gone => w
        end
    in
    (p, l) :: bind_entry_params he_open params kinds wanted env
  | _, _, _ => env
  end.

Fixpoint region_params_of (params : list variable)
    (kinds : list flambda_kind) : list variable :=
  match params, kinds with
  | p :: params, kind :: kinds =>
    if kind_eqb kind Region
    then p :: region_params_of params kinds
    else region_params_of params kinds
  | _, _ => []
  end.

(* Whether a handler bound in the state [cs] may have the entry: its
   parameters are distinct, are none of the region variables of [cs], and are
   as many as their kinds and their lifetimes; the regions it is entered
   with are distinct, each a region parameter or a region open where it is
   bound. *)
Definition entry_fits (cs : check_state) (params : list variable)
    (kinds : list flambda_kind) (entry : handler_entry) : bool :=
  (length kinds =? length params)
  && (length (he_params entry) =? length params)
  && distinct params
  && forallb (not_a_region cs) params
  && distinct (he_open entry)
  && forallb
       (fun r =>
          among r (region_params_of params kinds) || among r (cs_open cs))
       (he_open entry).

(* The state in which a handler is checked: the state where it is bound,
   with its entry. *)
Definition handler_state (cs : check_state) (params : list variable)
    (kinds : list flambda_kind) (entry : handler_entry) : check_state :=
  Check_state
    (bind_entry_params (he_open entry) params kinds (he_params entry)
       (cs_env cs))
    (he_open entry)
    (region_params_of params kinds ++ cs_regions cs)
    (cs_conts cs)
    (bind_entry_params (he_open entry) params kinds (he_params entry)
       (cs_contents cs)).

Definition cont_entry_of (cert : certificate) (k : continuation)
    (h : continuation_handler) : cont_entry :=
  match h, lookup k (cert_handlers cert) with
  | Handler params metadata _, Some entry =>
    To_handler params (hm_params_kinds metadata) entry
  | _, None => Unreachable
  end.

Definition with_conts (cs : check_state)
    (conts : list (continuation * cont_entry)) : check_state :=
  Check_state (cs_env cs) (cs_open cs) (cs_regions cs) (conts ++ cs_conts cs)
    (cs_contents cs).

(* The state in which the body of code is checked: no region is open; the
   closure and the parameters live for ever, or, where the entry says that
   they may be local, as long as the code; and the two continuations of the
   code are in scope. *)
Definition code_state (entry : code_entry) (params : list variable)
    (my_closure : variable) (return_continuation exn_continuation
      : continuation) : check_state :=
  let env :=
    (my_closure, if ce_closure_local entry then Of_caller else Forever)
    :: combine params
         (map (fun flag : bool => if flag then Of_caller else Forever)
            (ce_params_local entry))
  in
  Check_state env [] []
    [(return_continuation, To_return (ce_returns_local entry));
     (exn_continuation, To_raise)]
    env.

Section Check.

Variable cert : certificate.

(* All the code that the machine can run: that of the static
   environment and that which the term binds. *)
Variable codes : list (code_id * code).

Fixpoint check_expr (cs : check_state) (e : expr) {struct e} : bool :=
  match e with
  (* A primitive of regions must have the shape that the conversion from
     Lambda gives it, or the machine has no step: a begin binds a variable
     of the kind [Region], an end one of the kind [Value]. *)
  | Let x kind (Prim (Region_primitive p) args) body =>
    match p, args with
    | (Begin_region | Begin_try_region), [] =>
      kind_eqb kind Region
      && not_a_region cs x
      && check_expr
           (Check_state ((x, Gone) :: cs_env cs) (x :: cs_open cs)
              (x :: cs_regions cs) (cs_conts cs)
              ((x, Gone) :: cs_contents cs))
           body
    | (End_region | End_try_region), [Var r] =>
      (* Decision D47. The regions above the one that is ended end
         with it. *)
      kind_eqb kind Value
      && not_a_region cs x
      && among r (cs_open cs)
      && check_expr
           (Check_state ((x, Forever) :: cs_env cs)
              (regions_below r (cs_open cs)) (cs_regions cs) (cs_conts cs)
              ((x, Forever) :: cs_contents cs))
           body
    | _, _ => false
    end
  | Let x kind defining_expr body =>
    let simples := simples_of_named defining_expr in
    not_a_region cs x
    && forallb (check_usable cs) simples
    && match marker_of x body with
       | Marker y region _ =>
         (* A local allocation. The machine has no step unless what is
            bound allocates and is of the kind [Value], and the region named
            is open (decision D47). A local closure must be of code whose
            closures may be local. The body of the second [Let], the
            marker, is taken from [body] so that the recursion is on a
            subterm. *)
         (is_allocation defining_expr || is_cell_allocation defining_expr)
         && kind_eqb kind Value
         && not_a_region cs y
         && match region with
            | None => true
            | Some (Var r) => among r (cs_open cs)
            | Some (Symbol _ | Const _) => false
            end
         && forallb (closure_may_be_local cert) (closure_code defining_expr)
         && match body with
            | Let _ _ _ body' =>
              (* What is read from a cell lives as long as the
                 shortest-lived of what it was made with; from another
                 local allocation, as long as the allocation. *)
              let made :=
                if is_cell_allocation defining_expr
                then shortest cs (map (lifetime_of cs) simples)
                else newest_lifetime cs
              in
              check_expr
                (bind_lifetimes y (newest_lifetime cs) made
                   (bind_lifetimes x (newest_lifetime cs) made cs))
                body'
            | _ => false
            end
       | Bad_marker => false
       | No_marker =>
         if is_allocation defining_expr || is_cell_allocation defining_expr
         then
           (* Decision D46: a heap allocation, a cell included, holds only
              values that live for ever. *)
           forallb (fun s => is_forever (lifetime_of cs s)) simples
           && check_expr (bind_lifetime x Forever cs) body
         else
           (* Decision D54: a store puts in a cell only a value that lives
              for ever, whatever the cell. The machine asks less
              (FlambdaRegionsSpec.store_fault), but the check knows of a
              cell only a region that it outlives. This is why what is read
              from a cell lives as long as what the cell was made with
              ([cs_contents]). *)
           match stored defining_expr with
           (* CR-someday mshinwell: The store guard refuses a value that does
              not live for ever even where it lives as long as the cell,
              which the machine allows (FlambdaRegionsSpec.store_fault). *)
           | Some (_, new) => is_forever (lifetime_of cs new)
           | None => true
           end
           && check_expr
                (bind_lifetimes x (named_lifetime cs defining_expr)
                   (named_contents cs defining_expr) cs)
                body
       end
  | Let_set_of_closures xs _ value_slots body =>
    (* The closures of a set, allocated in the heap: decision D46. *)
    forallb (not_a_region cs) xs
    && forallb (check_usable cs) (map snd value_slots)
    && forallb (fun s => is_forever (lifetime_of cs s)) (map snd value_slots)
    && check_expr (fold_right (fun x cs => bind_lifetime x Forever cs) cs xs)
         body
  | Let_static bindings body =>
    (* Decision D46. *)
    forallb (fun s => is_forever (lifetime_of cs s))
      (flat_map simples_of_binding bindings)
    && forallb check_binding bindings
    && check_expr cs body
  | Let_cont_non_recursive k h body =>
    check_handler cs k h
    && check_expr (with_conts cs [(k, cont_entry_of cert k h)]) body
  | Let_cont_recursive handlers body =>
    let cs' :=
      with_conts cs (map (fun '(k, h) => (k, cont_entry_of cert k h)) handlers)
    in
    forallb (fun '(k, h) => check_handler cs' k h) handlers
    && check_expr cs' body
  | Apply ap =>
    (* What the call returns goes to the return continuation; the
       exception continuation is given the exception, which lives for
       ever, and the extra arguments. *)
    match ap_callee ap with
    | Some callee => check_usable cs callee
    | None => true
    end
    && forallb (check_usable cs) (ap_args ap)
    && forallb (check_usable cs) (exn_extra_simples ap)
    && match call_result cert codes cs ap with
       | None => false
       | Some result =>
         jump_result cs (ap_continuation ap) result
         && jump cs (ap_exn_continuation ap)
              ((None, Forever)
               :: map (fun s => (Some s, lifetime_of cs s))
                    (exn_extra_simples ap))
       end
  | Apply_cont ac => jump cs (ac_continuation ac) (apply_cont_args cs ac)
  | Switch scrutinee arms =>
    check_usable cs scrutinee
    && forallb
         (fun '(_, ac) => jump cs (ac_continuation ac) (apply_cont_args cs ac))
         arms
  | Invalid => true
  end
(* A handler with no entry is not checked: nothing may jump to it. *)
with check_handler (cs : check_state) (k : continuation)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params metadata handler =>
    match lookup k (cert_handlers cert) with
    | None => true
    | Some entry =>
      let kinds := hm_params_kinds metadata in
      entry_fits cs params kinds entry
      && check_expr (handler_state cs params kinds entry) handler
    end
  end
with check_binding (binding : static_binding) {struct binding} : bool :=
  match binding with
  | Bind_code id c => check_code id c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
(* Code is checked against its entry. The code has a parameter, and the entry
   a flag, for each variable that its arity stands for; the machine does not
   test this at a call with too few arguments, which binds no parameter. If a
   callee that is not known may be given a local value, every parameter of
   every code may be; if such a callee may not return one, no code does. The
   parameters of tupled code, the fields of one tuple, may all be local or
   none. *)
with check_code (id : code_id) (c : code) {struct c} : bool :=
  match c with
  | Code params my_closure return_continuation exn_continuation metadata
      body =>
    match lookup id (cert_code cert) with
    | None => false
    | Some entry =>
      let flags := ce_params_local entry in
      (length flags =? length params)
      && (length params =? cardinal_unarized (cm_params_arity metadata))
      && distinct (my_closure :: params)
      && negb (Pos.eqb return_continuation exn_continuation)
      && (negb (cert_indirect_local cert) || forallb (fun flag => flag) flags)
      && (negb (cm_is_tupled metadata)
          || forallb (fun flag => flag) flags
          || forallb negb flags)
      && (negb (ce_returns_local entry) || cert_unknown_returns_local cert)
      && check_expr
           (code_state entry params my_closure return_continuation
              exn_continuation)
           body
    end
  end.

End Check.

(* ======================================================================== *)
(* The check of a term                                                      *)
(* ======================================================================== *)

(* The code that an expression binds. *)
Fixpoint code_of_expr (e : expr) : list (code_id * code) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => code_of_expr body
  | Let_static bindings body =>
    flat_map code_of_binding bindings ++ code_of_expr body
  | Let_cont_non_recursive _ h body => code_of_handler h ++ code_of_expr body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => code_of_handler h) handlers ++ code_of_expr body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with code_of_handler (h : continuation_handler) : list (code_id * code) :=
  match h with
  | Handler _ _ handler => code_of_expr handler
  end
with code_of_binding (binding : static_binding) : list (code_id * code) :=
  match binding with
  | Bind_code id c => (id, c) :: code_of_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end
with code_of_code (c : code) : list (code_id * code) :=
  match c with
  | Code _ _ _ _ _ body => code_of_expr body
  end.

(* All the code that a run of a term in a static environment can run: that of
   the static environment and that which the term binds. Code bound in the
   body of code is never bound by a run: a call of code whose body binds
   something static has no step (FlambdaSemanticsCallSpec.call_code, the test of
   [binds_statics]), and neither has a recursive [Let_cont] one of whose
   handlers does. *)
Definition all_code (statics : static_env) (e : expr)
    : list (code_id * code) :=
  static_code statics ++ code_of_expr e.

Definition initial_check_state : check_state :=
  Check_state [] [] [] [] [].

(* A value holds no partial application, however deep. *)
Fixpoint value_no_partial (v : value) : bool :=
  match v with
  | Value_const _ | Value_boxed_number _ | Value_location _
  | Value_symbol _ =>
    true
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_no_partial v) value_slots
  | Value_block _ fields => forallb value_no_partial fields
  | Value_immutable_array elements => forallb value_no_partial elements
  | Value_partial_application _ _ _ => false
  end.

Definition allocated_no_partial (allocated : statically_allocated_value)
    : bool :=
  match allocated with
  | Static_closure _ value_slots | Static_closure_of_set _ _ _ value_slots =>
    forallb (fun '(_, v) => value_no_partial v) value_slots
  | Static_block _ fields => forallb value_no_partial fields
  | Static_boxed_number contents => value_no_partial contents
  | Static_string _ | Static_imported _ => true
  | Static_immutable_array elements => forallb value_no_partial elements
  end.

(* The static environment holds no partial application. [unknown_call]
   relies on every partial application lacking an argument at least, which
   holds of one that a call makes; so the static environment that a run
   starts in is asked to hold none. That of a unit, made of its imports,
   holds none. What a [Let_static] of the term binds may hold one that a
   call made. *)
Definition statics_no_partial (statics : static_env) : bool :=
  forallb (fun '(_, allocated) => allocated_no_partial allocated)
    (static_values statics).

(* The check: no code is bound twice, the static environment holds no partial
   application, every code of the static environment passes against its
   entry, and the term passes [check_expr] from the initial check state. *)
Definition region_check (cert : certificate) (statics : static_env)
    (e : expr) : bool :=
  let codes := all_code statics e in
  distinct (map fst codes)
  (* CR-someday mshinwell: [statics_no_partial] leaves out runs from a static
     environment that holds a partial application, even one that lacks an
     argument. *)
  && statics_no_partial statics
  && forallb (fun '(id, c) => check_code cert codes id c) (static_code statics)
  && check_expr cert codes initial_check_state e.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* If a term passes the check, with any certificate, then wherever its run
   from its first state stops without a step the fault is [No_plain_step]:
   [step] has no step there. So the run does not stop under decisions D45,
   D46, D47 or D54, for a region used as a value, or at a primitive of
   regions that is not as the conversion makes it. The theorem assumes
   [region_names_fresh]: the symbols that the machine draws from [base] on
   are none of the term or of the static environment, which holds no
   location. *)
Definition region_check_fault_statement : Prop :=
  ∀ (cert : certificate) (statics : static_env) (base : symbol) (e : expr)
    (fuel : nat) (fault : region_fault),
    region_check cert statics e = true ->
    region_names_fresh base e statics = true ->
    region_run fuel (initial_region_state e statics base)
    = Region_undefined fault ->
    fault = No_plain_step.

(* The run from [rs] on the machine of regions never stops without a step. *)
Definition region_safe (rs : region_state) : Prop :=
  ∀ (fuel : nat) (fault : region_fault),
    region_run fuel rs <> Region_undefined fault.

(* The regions of a term add no fault to it: wherever its run on the machine
   of regions stops without a step, the run of the term with its regions
   dropped goes wrong. The two statements below take it as a premise;
   FlambdaRegionsCheckSoundSpec.v states that a term that passes the check
   has it, under [region_names_fresh] and [erasable]. *)
Definition regions_add_no_fault (e : expr) (statics : static_env)
    (base : symbol) : Prop :=
  ∀ (fuel : nat) (fault : region_fault),
    region_run fuel (initial_region_state e statics base)
    = Region_undefined fault ->
    behaves (erased_initial_state e statics) Goes_wrong.

(* The theorem assumes [refines] of the two terms with their regions dropped,
   from their first states: a relation of the model, not a verdict of the
   validation (FlambdaRegionsCheckSoundSpec.v has statements with a verdict
   in its place). It assumes that the term before, with its regions dropped,
   does not go wrong, and that the regions of the term after add no fault to
   it. Then the term after, with its regions, never stops without a step.
   Nothing is asked of the regions of the term before. *)
Definition checked_after_safe_statement : Prop :=
  ∀ (statics : static_env) (base : symbol) (before after : expr),
    refines (erased_initial_state before statics)
      (erased_initial_state after statics) ->
    (* CR-someday mshinwell: This premise, here and in
       [checked_exits_agree_statement], leaves out a term before whose run
       with its regions dropped goes wrong. *)
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    regions_add_no_fault after statics base ->
    region_safe (initial_region_state after statics base).

(* Under the premises of [checked_after_safe_statement], and the freshness
   and [erasable] of both terms, an exit of the term before on the machine
   of regions is an exit of the term after, through the same continuation.
   The values of both exits are related by [value_erased_if_usable] to one
   list [us]: each that may be evaluated or is a location is erased to the
   value at its place in [us]. *)
Definition checked_exits_agree_statement : Prop :=
  ∀ (statics : static_env) (base : symbol) (before after : expr),
    region_names_fresh base before statics = true ->
    region_names_fresh base after statics = true ->
    erasable before statics = true ->
    erasable after statics = true ->
    refines (erased_initial_state before statics)
      (erased_initial_state after statics) ->
    ~ behaves (erased_initial_state before statics) Goes_wrong ->
    regions_add_no_fault after statics base ->
    ∀ (fuel : nat) (k : continuation) (vs : list value) (rs : region_state),
      region_run fuel (initial_region_state before statics base)
      = Region_exit k vs rs ->
      ∃ (fuel' : nat) (ws : list value) (rs' : region_state)
        (us : list value),
        region_run fuel' (initial_region_state after statics base)
        = Region_exit k ws rs'
        ∧ Forall2 (value_erased_if_usable rs) vs us
        ∧ Forall2 (value_erased_if_usable rs') ws us.
