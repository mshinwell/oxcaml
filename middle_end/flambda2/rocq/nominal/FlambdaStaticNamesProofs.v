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


(* Proofs of the statements of FlambdaStaticNamesSpec.v. Nothing here
   needs review.

   A renaming moves a symbol and a code id by a permutation, so the
   laws on names are those of permutations: the composition is the
   permutation of the concatenation, and the reverse undoes a
   permutation. Each law on terms goes by the mutual recursion on
   terms, handlers, static bindings and code that the action is
   defined by, with an induction on each list of bindings and of
   handlers; each law on values and continuations goes by the
   induction through the lists that they hold. The inverse is the
   composition with the inverse, which fixes every name. A lookup goes
   through the action because a permutation is one to one. The rule
   of alpha-equivalence that renames goes through because the action
   commutes with the renaming and keeps the free names and the
   closedness of code. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsStateSpec
  FlambdaSemanticsStateProofs FlambdaSemanticsSpec FlambdaHeapLawsProofs
  FlambdaBindersSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaContextSpec FlambdaNominalSpec FlambdaNominalProofs
  FlambdaNameAbstractionSpec FlambdaAlphaSpec FlambdaAlphaProofs
  FlambdaEquivarianceSpec FlambdaLocationsSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Lists                                                                    *)
(* ======================================================================== *)

(* A map fixes a list where its function fixes each element; for a list
   of pairs, where it fixes each component that it changes. *)
Lemma map_fixed_Forall {A : Type} (f : A -> A) (l : list A) :
  Forall (fun a => f a = a) l -> map f l = l.
Proof.
  intros Hall. induction Hall as [ | a l Ha _ IH]; simpl; [ reflexivity | ].
  rewrite Ha, IH. reflexivity.
Qed.

Lemma map_fixed_by {A : Type} (f : A -> A) :
  (∀ a : A, f a = a) -> ∀ l : list A, map f l = l.
Proof.
  intros Hf l. apply map_fixed_Forall, Forall_forall. intros a _. apply Hf.
Qed.

Lemma map_snd_fixed_Forall {K A : Type} (f : A -> A) (l : list (K * A)) :
  Forall (fun x => f (snd x) = snd x) l ->
  map (fun x => (fst x, f (snd x))) l = l.
Proof.
  intros Hall. induction Hall as [ | [k a] l Ha _ IH]; simpl;
    [ reflexivity | ].
  simpl in Ha. rewrite Ha, IH. reflexivity.
Qed.

Lemma map_snd_fixed_by {K A : Type} (f : A -> A) :
  (∀ a : A, f a = a) ->
  ∀ l : list (K * A), map (fun x => (fst x, f (snd x))) l = l.
Proof.
  intros Hf l. apply map_snd_fixed_Forall, Forall_forall. intros x _.
  apply Hf.
Qed.

Lemma map_fst_fixed_by {A B : Type} (f : A -> A) :
  (∀ a : A, f a = a) ->
  ∀ l : list (A * B), map (fun x => (f (fst x), snd x)) l = l.
Proof.
  intros Hf l. induction l as [ | [a b] l IH]; simpl; [ reflexivity | ].
  rewrite Hf, IH. reflexivity.
Qed.

Lemma map_pair_fixed_by {A B : Type} (f : A -> A) (g : B -> B) :
  (∀ a : A, f a = a) -> (∀ b : B, g b = b) ->
  ∀ l : list (A * B), map (fun x => (f (fst x), g (snd x))) l = l.
Proof.
  intros Hf Hg l. induction l as [ | [a b] l IH]; simpl; [ reflexivity | ].
  rewrite Hf, Hg, IH. reflexivity.
Qed.

(* A map by a function that is the composition of two is the map by the
   one after the map by the other. *)
Lemma map_compose_Forall {A : Type} (f g h : A -> A) (l : list A) :
  Forall (fun a => f a = g (h a)) l -> map f l = map g (map h l).
Proof.
  intros Hall. induction Hall as [ | a l Ha _ IH]; simpl; [ reflexivity | ].
  rewrite Ha, IH. reflexivity.
Qed.

Lemma map_compose_by {A : Type} (f g h : A -> A) :
  (∀ a : A, f a = g (h a)) -> ∀ l : list A, map f l = map g (map h l).
Proof.
  intros Hf l. apply map_compose_Forall, Forall_forall. intros a _.
  apply Hf.
Qed.

Lemma map_snd_compose_Forall {K A : Type} (f g h : A -> A)
    (l : list (K * A)) :
  Forall (fun x => f (snd x) = g (h (snd x))) l ->
  map (fun x => (fst x, f (snd x))) l
  = map (fun x => (fst x, g (snd x)))
      (map (fun x => (fst x, h (snd x))) l).
Proof.
  intros Hall. induction Hall as [ | [k a] l Ha _ IH]; simpl;
    [ reflexivity | ].
  simpl in Ha. rewrite Ha, IH. reflexivity.
Qed.

Lemma map_snd_compose_by {K A : Type} (f g h : A -> A) :
  (∀ a : A, f a = g (h a)) ->
  ∀ l : list (K * A),
    map (fun x => (fst x, f (snd x))) l
    = map (fun x => (fst x, g (snd x)))
        (map (fun x => (fst x, h (snd x))) l).
Proof.
  intros Hf l. apply map_snd_compose_Forall, Forall_forall. intros x _.
  apply Hf.
Qed.

Lemma map_fst_compose_by {A B : Type} (f g h : A -> A) :
  (∀ a : A, f a = g (h a)) ->
  ∀ l : list (A * B),
    map (fun x => (f (fst x), snd x)) l
    = map (fun x => (g (fst x), snd x))
        (map (fun x => (h (fst x), snd x)) l).
Proof.
  intros Hf l. induction l as [ | [a b] l IH]; simpl; [ reflexivity | ].
  rewrite Hf, IH. reflexivity.
Qed.

Lemma map_pair_compose_by {A B : Type} (f g h : A -> A) (f' g' h' : B -> B) :
  (∀ a : A, f a = g (h a)) -> (∀ b : B, f' b = g' (h' b)) ->
  ∀ l : list (A * B),
    map (fun x => (f (fst x), f' (snd x))) l
    = map (fun x => (g (fst x), g' (snd x)))
        (map (fun x => (h (fst x), h' (snd x))) l).
Proof.
  intros Hf Hf' l. induction l as [ | [a b] l IH]; simpl; [ reflexivity | ].
  rewrite Hf, Hf', IH. reflexivity.
Qed.

(* Two maps whose functions commute may be taken in either order. *)
Lemma map_commute_Forall {A : Type} (f g f' g' : A -> A) (l : list A) :
  Forall (fun a => f (g a) = g' (f' a)) l ->
  map f (map g l) = map g' (map f' l).
Proof.
  intros Hall. induction Hall as [ | a l Ha _ IH]; simpl; [ reflexivity | ].
  rewrite Ha, IH. reflexivity.
Qed.

Lemma map_commute_by {A : Type} (f g f' g' : A -> A) :
  (∀ a : A, f (g a) = g' (f' a)) ->
  ∀ l : list A, map f (map g l) = map g' (map f' l).
Proof.
  intros Hf l. apply map_commute_Forall, Forall_forall. intros a _.
  apply Hf.
Qed.

Lemma map_snd_commute_Forall {K A : Type} (f g f' g' : A -> A)
    (l : list (K * A)) :
  Forall (fun x => f (g (snd x)) = g' (f' (snd x))) l ->
  map (fun x => (fst x, f (snd x))) (map (fun x => (fst x, g (snd x))) l)
  = map (fun x => (fst x, g' (snd x)))
      (map (fun x => (fst x, f' (snd x))) l).
Proof.
  intros Hall. induction Hall as [ | [k a] l Ha _ IH]; simpl;
    [ reflexivity | ].
  simpl in Ha. rewrite Ha, IH. reflexivity.
Qed.

Lemma map_snd_commute_by {K A : Type} (f g f' g' : A -> A) :
  (∀ a : A, f (g a) = g' (f' a)) ->
  ∀ l : list (K * A),
    map (fun x => (fst x, f (snd x))) (map (fun x => (fst x, g (snd x))) l)
    = map (fun x => (fst x, g' (snd x)))
        (map (fun x => (fst x, f' (snd x))) l).
Proof.
  intros Hf l. apply map_snd_commute_Forall, Forall_forall. intros x _.
  apply Hf.
Qed.

Lemma map_fst_commute_by {A B : Type} (f g f' g' : A -> A) :
  (∀ a : A, f (g a) = g' (f' a)) ->
  ∀ l : list (A * B),
    map (fun x => (f (fst x), snd x)) (map (fun x => (g (fst x), snd x)) l)
    = map (fun x => (g' (fst x), snd x))
        (map (fun x => (f' (fst x), snd x)) l).
Proof.
  intros Hf l. induction l as [ | [a b] l IH]; simpl; [ reflexivity | ].
  rewrite Hf, IH. reflexivity.
Qed.

(* ======================================================================== *)
(* Names                                                                    *)
(* ======================================================================== *)

Lemma relabel_symbol_compose (second first : static_renaming) (s : symbol) :
  relabel_symbol (compose_static_renaming second first) s
  = relabel_symbol second (relabel_symbol first s).
Proof. unfold relabel_symbol. apply permute_app. Qed.

Lemma relabel_code_id_compose (second first : static_renaming)
    (id : code_id) :
  relabel_code_id (compose_static_renaming second first) id
  = relabel_code_id second (relabel_code_id first id).
Proof. unfold relabel_code_id. apply permute_app. Qed.

Theorem relabel_names_inverse : relabel_names_inverse_statement.
Proof.
  intros r name. unfold relabel_symbol, relabel_code_id.
  split; [ apply permute_rev_l | ].
  split; [ apply permute_rev_r | ].
  split; [ apply permute_rev_l | apply permute_rev_r ].
Qed.

(* The composition of a renaming with its inverse, in either order,
   fixes every symbol and every code id. *)
Lemma inverse_after_fixes (r : static_renaming) :
  (∀ s : symbol,
     relabel_symbol
       (compose_static_renaming (inverse_static_renaming r) r) s = s)
  ∧ (∀ id : code_id,
       relabel_code_id
         (compose_static_renaming (inverse_static_renaming r) r) id = id).
Proof.
  split; intros name;
    [ rewrite relabel_symbol_compose | rewrite relabel_code_id_compose ];
    apply (relabel_names_inverse r name).
Qed.

Lemma after_inverse_fixes (r : static_renaming) :
  (∀ s : symbol,
     relabel_symbol
       (compose_static_renaming r (inverse_static_renaming r)) s = s)
  ∧ (∀ id : code_id,
       relabel_code_id
         (compose_static_renaming r (inverse_static_renaming r)) id = id).
Proof.
  split; intros name;
    [ rewrite relabel_symbol_compose | rewrite relabel_code_id_compose ];
    apply (relabel_names_inverse r name).
Qed.

(* Two renamed names are equal where the names are. *)
Lemma relabel_symbol_eqb (r : static_renaming) (s s' : symbol) :
  Pos.eqb (relabel_symbol r s) (relabel_symbol r s') = Pos.eqb s s'.
Proof. apply permute_eqb. Qed.

Lemma relabel_code_id_eqb (r : static_renaming) (id id' : code_id) :
  Pos.eqb (relabel_code_id r id) (relabel_code_id r id') = Pos.eqb id id'.
Proof. apply permute_eqb. Qed.

(* ======================================================================== *)
(* A renaming that fixes every name                                         *)
(* ======================================================================== *)

Section Fixed.

Variable r : static_renaming.
Hypothesis Hsymbol : ∀ s : symbol, relabel_symbol r s = s.
Hypothesis Hcode_id : ∀ id : code_id, relabel_code_id r id = id.

Lemma relabel_simple_fixed (s : simple) : relabel_simple r s = s.
Proof. destruct s; simpl; rewrite ?Hsymbol; reflexivity. Qed.

Lemma relabel_slot_simples_fixed (slots : list (value_slot * simple)) :
  relabel_slot_simples r slots = slots.
Proof. apply map_snd_fixed_by, relabel_simple_fixed. Qed.

Lemma relabel_function_decls_fixed
    (decls : list (function_slot * code_id)) :
  relabel_function_decls r decls = decls.
Proof. apply map_snd_fixed_by, Hcode_id. Qed.

Lemma relabel_named_fixed (d : named) : relabel_named r d = d.
Proof.
  destruct d; simpl;
    rewrite ?relabel_simple_fixed, ?(map_fixed_by _ relabel_simple_fixed),
      ?relabel_slot_simples_fixed, ?relabel_function_decls_fixed,
      ?Hcode_id;
    reflexivity.
Qed.

Lemma relabel_static_const_fixed (const : static_const) :
  relabel_static_const r const = const.
Proof.
  destruct const; simpl;
    rewrite ?relabel_simple_fixed, ?(map_fixed_by _ relabel_simple_fixed),
      ?relabel_slot_simples_fixed, ?relabel_function_decls_fixed,
      ?(map_snd_fixed_by _ Hsymbol), ?Hcode_id;
    reflexivity.
Qed.

Lemma relabel_apply_fixed (ap : apply_expr) : relabel_apply r ap = ap.
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold relabel_apply. simpl.
  rewrite (map_fixed_by _ relabel_simple_fixed),
    (map_fst_fixed_by _ relabel_simple_fixed).
  destruct callee as [callee | ]; simpl; rewrite ?relabel_simple_fixed;
    destruct kind as [code | | [code_ids | ]]; simpl;
    rewrite ?Hcode_id, ?(map_fixed_by _ Hcode_id); reflexivity.
Qed.

Lemma relabel_apply_cont_fixed (ac : apply_cont) :
  relabel_apply_cont r ac = ac.
Proof.
  destruct ac as [k args trap]. unfold relabel_apply_cont. simpl.
  rewrite (map_fixed_by _ relabel_simple_fixed). reflexivity.
Qed.

Lemma relabel_code_metadata_fixed (m : code_metadata) :
  relabel_code_metadata r m = m.
Proof.
  destruct m as [pa ps ra rs tupled stub [older | ] used];
    unfold relabel_code_metadata; simpl; rewrite ?Hcode_id; reflexivity.
Qed.

Fixpoint relabel_expr_fixed (e : expr) : relabel_expr r e = e
with relabel_handler_fixed (h : continuation_handler) :
  relabel_handler r h = h
with relabel_static_binding_fixed (binding : static_binding) :
  relabel_static_binding r binding = binding
with relabel_code_fixed (c : code) : relabel_code r c = c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite relabel_named_fixed, relabel_expr_fixed. reflexivity.
    + rewrite relabel_function_decls_fixed, relabel_slot_simples_fixed,
        relabel_expr_fixed.
      reflexivity.
    + rewrite relabel_expr_fixed. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_static_binding_fixed, IH. reflexivity.
    + rewrite relabel_handler_fixed, relabel_expr_fixed. reflexivity.
    + rewrite relabel_expr_fixed. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_handler_fixed, IH. reflexivity.
    + rewrite relabel_apply_fixed. reflexivity.
    + rewrite relabel_apply_cont_fixed. reflexivity.
    + rewrite relabel_simple_fixed,
        (map_snd_fixed_by _ relabel_apply_cont_fixed).
      reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite relabel_expr_fixed. reflexivity.
  - destruct binding as [id c | id | s const]; simpl;
      rewrite ?Hcode_id, ?Hsymbol.
    + rewrite relabel_code_fixed. reflexivity.
    + reflexivity.
    + rewrite relabel_static_const_fixed. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite relabel_code_metadata_fixed, relabel_expr_fixed. reflexivity.
Qed.

(* The handlers of a recursive [Let_cont] and of a continuation. *)
Lemma relabel_handlers_fixed
    (handlers : list (continuation * continuation_handler)) :
  map (fun '(k, h) => (k, relabel_handler r h)) handlers = handlers.
Proof.
  induction handlers as [ | [k h] handlers IH]; simpl; [ reflexivity | ].
  rewrite relabel_handler_fixed, IH. reflexivity.
Qed.

Lemma relabel_value_fixed (v : value) : relabel_value r v = v.
Proof.
  induction v as [c | code slots IH | slot decls slots IH | s | tag fields IH
                 | elements IH | c | l
                 | callee args args_arity IHcallee IHargs]
    using value_induction; simpl.
  - reflexivity.
  - rewrite Hcode_id, (map_snd_fixed_Forall _ slots IH). reflexivity.
  - rewrite relabel_function_decls_fixed, (map_snd_fixed_Forall _ slots IH).
    reflexivity.
  - rewrite Hsymbol. reflexivity.
  - rewrite (map_fixed_Forall _ fields IH). reflexivity.
  - rewrite (map_fixed_Forall _ elements IH). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHcallee, (map_fixed_Forall _ args IHargs). reflexivity.
Qed.

Lemma relabel_static_value_fixed (a : statically_allocated_value) :
  relabel_static_value r a = a.
Proof.
  destruct a; simpl;
    rewrite ?Hcode_id, ?relabel_value_fixed,
      ?(map_fixed_by _ relabel_value_fixed),
      ?(map_snd_fixed_by _ relabel_value_fixed),
      ?(map_snd_fixed_by _ Hsymbol), ?relabel_function_decls_fixed;
    reflexivity.
Qed.

Lemma relabel_static_env_fixed (statics : static_env) :
  relabel_static_env r statics = statics.
Proof.
  destruct statics as [code values]. unfold relabel_static_env. simpl.
  rewrite (map_pair_fixed_by _ _ Hcode_id relabel_code_fixed),
    (map_pair_fixed_by _ _ Hsymbol relabel_static_value_fixed).
  reflexivity.
Qed.

Lemma relabel_cell_fixed (c : cell) : relabel_cell r c = c.
Proof.
  destruct c; simpl; rewrite (map_fixed_by _ relabel_value_fixed);
    reflexivity.
Qed.

Lemma relabel_heap_fixed (h : heap) : relabel_heap r h = h.
Proof. apply map_snd_fixed_by, relabel_cell_fixed. Qed.

Lemma relabel_env_fixed (vars : env) : relabel_env r vars = vars.
Proof. apply map_snd_fixed_by, relabel_value_fixed. Qed.

Lemma relabel_cont_value_fixed (c : cont_value) :
  relabel_cont_value r c = c.
Proof.
  induction c as [h vars conts recursive IH | k | c extra IH
                 | remaining remaining_arity return_arity return_to exn_to
                     IHreturn IHexn
                 | kinds return_to IHreturn_at]
    using cont_value_induction; simpl.
  - rewrite relabel_handler_fixed, relabel_env_fixed,
      (map_snd_fixed_Forall _ conts IH), relabel_handlers_fixed.
    reflexivity.
  - reflexivity.
  - rewrite IH, (map_fixed_by _ relabel_value_fixed). reflexivity.
  - rewrite IHreturn, IHexn, (map_fixed_by _ relabel_value_fixed).
    reflexivity.
  - rewrite IHreturn_at. reflexivity.
Qed.

Lemma relabel_cont_env_fixed (conts : cont_env) :
  relabel_cont_env r conts = conts.
Proof. apply map_snd_fixed_by, relabel_cont_value_fixed. Qed.

Lemma relabel_state_fixed (s : state) : relabel_state r s = s.
Proof.
  destruct s as [e vars conts statics hp rd]. unfold relabel_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite relabel_expr_fixed, relabel_env_fixed, relabel_cont_env_fixed,
    relabel_static_env_fixed, relabel_heap_fixed.
  reflexivity.
Qed.

End Fixed.

(* ======================================================================== *)
(* Composition                                                              *)
(* ======================================================================== *)

Section Compose.

Variables second first : static_renaming.

Local Abbreviation both := (compose_static_renaming second first).

Lemma relabel_simple_compose (s : simple) :
  relabel_simple both s = relabel_simple second (relabel_simple first s).
Proof. destruct s; simpl; rewrite ?relabel_symbol_compose; reflexivity. Qed.

Lemma relabel_slot_simples_compose (slots : list (value_slot * simple)) :
  relabel_slot_simples both slots
  = relabel_slot_simples second (relabel_slot_simples first slots).
Proof. apply map_snd_compose_by, relabel_simple_compose. Qed.

Lemma relabel_function_decls_compose
    (decls : list (function_slot * code_id)) :
  relabel_function_decls both decls
  = relabel_function_decls second (relabel_function_decls first decls).
Proof. apply map_snd_compose_by, relabel_code_id_compose. Qed.

Lemma relabel_named_compose (d : named) :
  relabel_named both d = relabel_named second (relabel_named first d).
Proof.
  destruct d; simpl;
    rewrite ?relabel_simple_compose,
      ?(map_compose_by _ _ _ relabel_simple_compose),
      ?relabel_slot_simples_compose, ?relabel_function_decls_compose,
      ?relabel_code_id_compose;
    reflexivity.
Qed.

Lemma relabel_static_const_compose (const : static_const) :
  relabel_static_const both const
  = relabel_static_const second (relabel_static_const first const).
Proof.
  destruct const; simpl;
    rewrite ?relabel_simple_compose,
      ?(map_compose_by _ _ _ relabel_simple_compose),
      ?relabel_slot_simples_compose, ?relabel_function_decls_compose,
      ?(map_snd_compose_by _ _ _ (relabel_symbol_compose second first)),
      ?relabel_code_id_compose;
    reflexivity.
Qed.

Lemma relabel_apply_compose (ap : apply_expr) :
  relabel_apply both ap = relabel_apply second (relabel_apply first ap).
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold relabel_apply. simpl.
  rewrite (map_compose_by _ _ _ relabel_simple_compose),
    (map_fst_compose_by _ _ _ relabel_simple_compose).
  destruct callee as [callee | ]; simpl; rewrite ?relabel_simple_compose;
    destruct kind as [code | | [code_ids | ]]; simpl;
    rewrite ?relabel_code_id_compose,
      ?(map_compose_by _ _ _ (relabel_code_id_compose second first));
    reflexivity.
Qed.

Lemma relabel_apply_cont_compose (ac : apply_cont) :
  relabel_apply_cont both ac
  = relabel_apply_cont second (relabel_apply_cont first ac).
Proof.
  destruct ac as [k args trap]. unfold relabel_apply_cont. simpl.
  rewrite (map_compose_by _ _ _ relabel_simple_compose). reflexivity.
Qed.

Lemma relabel_code_metadata_compose (m : code_metadata) :
  relabel_code_metadata both m
  = relabel_code_metadata second (relabel_code_metadata first m).
Proof.
  destruct m as [pa ps ra rs tupled stub [older | ] used];
    unfold relabel_code_metadata; simpl; rewrite ?relabel_code_id_compose;
    reflexivity.
Qed.

Fixpoint relabel_expr_compose_aux (e : expr) :
  relabel_expr both e = relabel_expr second (relabel_expr first e)
with relabel_handler_compose (h : continuation_handler) :
  relabel_handler both h = relabel_handler second (relabel_handler first h)
with relabel_static_binding_compose (binding : static_binding) :
  relabel_static_binding both binding
  = relabel_static_binding second (relabel_static_binding first binding)
with relabel_code_compose (c : code) :
  relabel_code both c = relabel_code second (relabel_code first c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite relabel_named_compose, relabel_expr_compose_aux. reflexivity.
    + rewrite relabel_function_decls_compose, relabel_slot_simples_compose,
        relabel_expr_compose_aux.
      reflexivity.
    + rewrite relabel_expr_compose_aux. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_static_binding_compose, IH. reflexivity.
    + rewrite relabel_handler_compose, relabel_expr_compose_aux.
      reflexivity.
    + rewrite relabel_expr_compose_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_handler_compose, IH. reflexivity.
    + rewrite relabel_apply_compose. reflexivity.
    + rewrite relabel_apply_cont_compose. reflexivity.
    + rewrite relabel_simple_compose,
        (map_snd_compose_by _ _ _ relabel_apply_cont_compose).
      reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite relabel_expr_compose_aux. reflexivity.
  - destruct binding as [id c | id | s const]; simpl;
      rewrite ?relabel_code_id_compose, ?relabel_symbol_compose.
    + rewrite relabel_code_compose. reflexivity.
    + reflexivity.
    + rewrite relabel_static_const_compose. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite relabel_code_metadata_compose, relabel_expr_compose_aux.
    reflexivity.
Qed.

Lemma relabel_handlers_compose
    (handlers : list (continuation * continuation_handler)) :
  map (fun '(k, h) => (k, relabel_handler both h)) handlers
  = map (fun '(k, h) => (k, relabel_handler second h))
      (map (fun '(k, h) => (k, relabel_handler first h)) handlers).
Proof.
  induction handlers as [ | [k h] handlers IH]; simpl; [ reflexivity | ].
  rewrite relabel_handler_compose, IH. reflexivity.
Qed.

Lemma relabel_value_compose (v : value) :
  relabel_value both v = relabel_value second (relabel_value first v).
Proof.
  induction v as [c | code slots IH | slot decls slots IH | s | tag fields IH
                 | elements IH | c | l
                 | callee args args_arity IHcallee IHargs]
    using value_induction; simpl.
  - reflexivity.
  - rewrite relabel_code_id_compose, (map_snd_compose_Forall _ _ _ slots IH).
    reflexivity.
  - rewrite relabel_function_decls_compose,
      (map_snd_compose_Forall _ _ _ slots IH).
    reflexivity.
  - rewrite relabel_symbol_compose. reflexivity.
  - rewrite (map_compose_Forall _ _ _ fields IH). reflexivity.
  - rewrite (map_compose_Forall _ _ _ elements IH). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHcallee, (map_compose_Forall _ _ _ args IHargs). reflexivity.
Qed.

Lemma relabel_static_value_compose (a : statically_allocated_value) :
  relabel_static_value both a
  = relabel_static_value second (relabel_static_value first a).
Proof.
  destruct a; simpl;
    rewrite ?relabel_code_id_compose, ?relabel_value_compose,
      ?(map_compose_by _ _ _ relabel_value_compose),
      ?(map_snd_compose_by _ _ _ relabel_value_compose),
      ?(map_snd_compose_by _ _ _ (relabel_symbol_compose second first)),
      ?relabel_function_decls_compose;
    reflexivity.
Qed.

Lemma relabel_static_env_compose (statics : static_env) :
  relabel_static_env both statics
  = relabel_static_env second (relabel_static_env first statics).
Proof.
  destruct statics as [code values]. unfold relabel_static_env. simpl.
  rewrite (map_pair_compose_by _ _ _ _ _ _
             (relabel_code_id_compose second first) relabel_code_compose),
    (map_pair_compose_by _ _ _ _ _ _ (relabel_symbol_compose second first)
       relabel_static_value_compose).
  reflexivity.
Qed.

Lemma relabel_cell_compose (c : cell) :
  relabel_cell both c = relabel_cell second (relabel_cell first c).
Proof.
  destruct c; simpl; rewrite (map_compose_by _ _ _ relabel_value_compose);
    reflexivity.
Qed.

Lemma relabel_heap_compose (h : heap) :
  relabel_heap both h = relabel_heap second (relabel_heap first h).
Proof. apply map_snd_compose_by, relabel_cell_compose. Qed.

Lemma relabel_env_compose (vars : env) :
  relabel_env both vars = relabel_env second (relabel_env first vars).
Proof. apply map_snd_compose_by, relabel_value_compose. Qed.

Lemma relabel_cont_value_compose (c : cont_value) :
  relabel_cont_value both c
  = relabel_cont_value second (relabel_cont_value first c).
Proof.
  induction c as [h vars conts recursive IH | k | c extra IH
                 | remaining remaining_arity return_arity return_to exn_to
                     IHreturn IHexn
                 | kinds return_to IHreturn_at]
    using cont_value_induction; simpl.
  - rewrite relabel_handler_compose, relabel_env_compose,
      (map_snd_compose_Forall _ _ _ conts IH), relabel_handlers_compose.
    reflexivity.
  - reflexivity.
  - rewrite IH, (map_compose_by _ _ _ relabel_value_compose). reflexivity.
  - rewrite IHreturn, IHexn, (map_compose_by _ _ _ relabel_value_compose).
    reflexivity.
  - rewrite IHreturn_at. reflexivity.
Qed.

Lemma relabel_cont_env_compose (conts : cont_env) :
  relabel_cont_env both conts
  = relabel_cont_env second (relabel_cont_env first conts).
Proof. apply map_snd_compose_by, relabel_cont_value_compose. Qed.

Lemma relabel_state_compose_aux (s : state) :
  relabel_state both s = relabel_state second (relabel_state first s).
Proof.
  destruct s as [e vars conts statics hp rd]. unfold relabel_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite relabel_expr_compose_aux, relabel_env_compose,
    relabel_cont_env_compose, relabel_static_env_compose,
    relabel_heap_compose.
  reflexivity.
Qed.

End Compose.

(* ======================================================================== *)
(* The group laws                                                           *)
(* ======================================================================== *)

Theorem relabel_expr_identity : relabel_expr_identity_statement.
Proof. intros e. apply relabel_expr_fixed; intros name; reflexivity. Qed.

Theorem relabel_expr_compose : relabel_expr_compose_statement.
Proof. exact relabel_expr_compose_aux. Qed.

Theorem relabel_expr_inverse : relabel_expr_inverse_statement.
Proof.
  intros r e. rewrite <- !relabel_expr_compose_aux.
  destruct (inverse_after_fixes r) as [Hsymbol Hcode_id].
  destruct (after_inverse_fixes r) as [Hsymbol' Hcode_id'].
  split; apply relabel_expr_fixed; assumption.
Qed.

Theorem relabel_state_identity : relabel_state_identity_statement.
Proof. intros s. apply relabel_state_fixed; intros name; reflexivity. Qed.

Theorem relabel_state_compose : relabel_state_compose_statement.
Proof. exact relabel_state_compose_aux. Qed.

Theorem relabel_state_inverse : relabel_state_inverse_statement.
Proof.
  intros r s. rewrite <- !relabel_state_compose_aux.
  destruct (inverse_after_fixes r) as [Hsymbol Hcode_id].
  destruct (after_inverse_fixes r) as [Hsymbol' Hcode_id'].
  split; apply relabel_state_fixed; assumption.
Qed.

(* ======================================================================== *)
(* The renaming of variables and continuations                              *)
(* ======================================================================== *)

Section Rename.

Variables (r : static_renaming) (rho : renaming).

Lemma relabel_rename_simple (s : simple) :
  relabel_simple r (rename_simple rho s)
  = rename_simple rho (relabel_simple r s).
Proof. destruct s; reflexivity. Qed.

Lemma relabel_rename_slot_simples (slots : list (value_slot * simple)) :
  relabel_slot_simples r
    (map (fun slot => (fst slot, rename_simple rho (snd slot))) slots)
  = map (fun slot => (fst slot, rename_simple rho (snd slot)))
      (relabel_slot_simples r slots).
Proof. apply map_snd_commute_by, relabel_rename_simple. Qed.

Lemma relabel_rename_named (d : named) :
  relabel_named r (rename_named rho d)
  = rename_named rho (relabel_named r d).
Proof.
  destruct d; simpl;
    rewrite ?relabel_rename_simple, ?relabel_rename_slot_simples,
      ?(map_commute_by _ _ _ _ relabel_rename_simple);
    reflexivity.
Qed.

Lemma relabel_rename_static_const (const : static_const) :
  relabel_static_const r (rename_static_const rho const)
  = rename_static_const rho (relabel_static_const r const).
Proof.
  destruct const; simpl;
    rewrite ?relabel_rename_simple, ?relabel_rename_slot_simples,
      ?(map_commute_by _ _ _ _ relabel_rename_simple);
    reflexivity.
Qed.

Lemma relabel_rename_apply (ap : apply_expr) :
  relabel_apply r (rename_apply rho ap)
  = rename_apply rho (relabel_apply r ap).
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold relabel_apply, rename_apply. simpl.
  rewrite (map_commute_by _ _ _ _ relabel_rename_simple),
    (map_fst_commute_by _ _ _ _ relabel_rename_simple).
  destruct callee as [callee | ]; simpl; rewrite ?relabel_rename_simple;
    reflexivity.
Qed.

Lemma relabel_rename_apply_cont (ac : apply_cont) :
  relabel_apply_cont r (rename_apply_cont rho ac)
  = rename_apply_cont rho (relabel_apply_cont r ac).
Proof.
  destruct ac as [k args trap]. unfold relabel_apply_cont, rename_apply_cont.
  simpl. rewrite (map_commute_by _ _ _ _ relabel_rename_simple).
  reflexivity.
Qed.

Fixpoint relabel_rename_expr_aux (e : expr) :
  relabel_expr r (rename_expr rho e) = rename_expr rho (relabel_expr r e)
with relabel_rename_handler (h : continuation_handler) :
  relabel_handler r (rename_handler rho h)
  = rename_handler rho (relabel_handler r h)
with relabel_rename_static_binding (binding : static_binding) :
  relabel_static_binding r (rename_static_binding rho binding)
  = rename_static_binding rho (relabel_static_binding r binding)
with relabel_rename_code (c : code) :
  relabel_code r (rename_code rho c) = rename_code rho (relabel_code r c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite relabel_rename_named, relabel_rename_expr_aux. reflexivity.
    + rewrite relabel_rename_slot_simples, relabel_rename_expr_aux.
      reflexivity.
    + rewrite relabel_rename_expr_aux. f_equal. rewrite !map_map.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_rename_static_binding, IH. reflexivity.
    + rewrite relabel_rename_handler, relabel_rename_expr_aux. reflexivity.
    + rewrite relabel_rename_expr_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite relabel_rename_handler, IH. reflexivity.
    + rewrite relabel_rename_apply. reflexivity.
    + rewrite relabel_rename_apply_cont. reflexivity.
    + rewrite relabel_rename_simple,
        (map_snd_commute_by _ _ _ _ relabel_rename_apply_cont).
      reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite relabel_rename_expr_aux. reflexivity.
  - destruct binding as [id c | id | s const]; simpl.
    + rewrite relabel_rename_code. reflexivity.
    + reflexivity.
    + rewrite relabel_rename_static_const. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite relabel_rename_expr_aux. reflexivity.
Qed.

Lemma relabel_rename_handlers
    (handlers : list (continuation * continuation_handler)) :
  map (fun '(k, h) => (k, relabel_handler r h)) (rename_handlers rho handlers)
  = rename_handlers rho
      (map (fun '(k, h) => (k, relabel_handler r h)) handlers).
Proof.
  unfold rename_handlers.
  induction handlers as [ | [k h] handlers IH]; simpl; [ reflexivity | ].
  rewrite relabel_rename_handler, IH. reflexivity.
Qed.

Lemma relabel_rename_env (vars : env) :
  relabel_env r (rename_env rho vars) = rename_env rho (relabel_env r vars).
Proof.
  unfold relabel_env, rename_env, map_values. rewrite !map_map.
  apply map_ext. intros [x v]. reflexivity.
Qed.

Lemma relabel_rename_cont_value (c : cont_value) :
  relabel_cont_value r (rename_cont_value rho c)
  = rename_cont_value rho (relabel_cont_value r c).
Proof.
  induction c as [h vars conts recursive IH | k | c extra IH
                 | remaining remaining_arity return_arity return_to exn_to
                     IHreturn IHexn
                 | kinds return_to IHreturn_at]
    using cont_value_induction; simpl.
  - rewrite relabel_rename_handler, relabel_rename_env,
      relabel_rename_handlers.
    f_equal. rewrite !map_map.
    induction IH as [ | [k c] conts Hc _ IHconts]; simpl; [ reflexivity | ].
    simpl in Hc. rewrite Hc, IHconts. reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IHreturn, IHexn. reflexivity.
  - rewrite IHreturn_at. reflexivity.
Qed.

Lemma relabel_rename_cont_env (conts : cont_env) :
  relabel_cont_env r (rename_cont_env rho conts)
  = rename_cont_env rho (relabel_cont_env r conts).
Proof.
  unfold relabel_cont_env, rename_cont_env. rewrite !map_map.
  apply map_ext. intros [k c]. simpl. rewrite relabel_rename_cont_value.
  reflexivity.
Qed.

Lemma relabel_rename_static_env (statics : static_env) :
  relabel_static_env r (rename_static_env rho statics)
  = rename_static_env rho (relabel_static_env r statics).
Proof.
  destruct statics as [code values].
  unfold relabel_static_env, rename_static_env, map_values. simpl. f_equal.
  rewrite !map_map. apply map_ext. intros [id c]. simpl.
  rewrite relabel_rename_code. reflexivity.
Qed.

End Rename.

Theorem relabel_rename_expr : relabel_rename_expr_statement.
Proof. exact relabel_rename_expr_aux. Qed.

Theorem relabel_rename_state : relabel_rename_state_statement.
Proof.
  intros r rho [e vars conts statics hp rd].
  unfold relabel_state, rename_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite relabel_rename_expr_aux, relabel_rename_env,
    relabel_rename_cont_env, relabel_rename_static_env.
  reflexivity.
Qed.

(* ======================================================================== *)
(* The permutation of locations                                             *)
(* ======================================================================== *)

Section Permute.

Variables (r : static_renaming) (p : permutation).

Lemma relabel_permute_value (v : value) :
  relabel_value r (permute_value p v) = permute_value p (relabel_value r v).
Proof.
  induction v as [c | code slots IH | slot decls slots IH | s | tag fields IH
                 | elements IH | c | l
                 | callee args args_arity IHcallee IHargs]
    using value_induction; simpl.
  - reflexivity.
  - rewrite (map_snd_commute_Forall _ _ _ _ slots IH). reflexivity.
  - rewrite (map_snd_commute_Forall _ _ _ _ slots IH). reflexivity.
  - reflexivity.
  - rewrite (map_commute_Forall _ _ _ _ fields IH). reflexivity.
  - rewrite (map_commute_Forall _ _ _ _ elements IH). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHcallee, (map_commute_Forall _ _ _ _ args IHargs).
    reflexivity.
Qed.

Lemma relabel_permute_static_value (a : statically_allocated_value) :
  relabel_static_value r (permute_static_value p a)
  = permute_static_value p (relabel_static_value r a).
Proof.
  destruct a; simpl;
    rewrite ?relabel_permute_value,
      ?(map_commute_by _ _ _ _ relabel_permute_value),
      ?(map_snd_commute_by _ _ _ _ relabel_permute_value);
    reflexivity.
Qed.

Lemma relabel_permute_cell (c : cell) :
  relabel_cell r (permute_cell p c) = permute_cell p (relabel_cell r c).
Proof.
  destruct c; simpl; rewrite (map_commute_by _ _ _ _ relabel_permute_value);
    reflexivity.
Qed.

Lemma relabel_permute_heap (h : heap) :
  relabel_heap r (permute_heap p h) = permute_heap p (relabel_heap r h).
Proof.
  unfold relabel_heap, permute_heap, map_values. rewrite !map_map.
  apply map_ext. intros [l c]. simpl. rewrite relabel_permute_cell.
  reflexivity.
Qed.

Lemma relabel_permute_env (vars : env) :
  relabel_env r (permute_env p vars) = permute_env p (relabel_env r vars).
Proof. apply map_snd_commute_by, relabel_permute_value. Qed.

Lemma relabel_permute_static_env (statics : static_env) :
  relabel_static_env r (permute_static_env p statics)
  = permute_static_env p (relabel_static_env r statics).
Proof.
  destruct statics as [code values].
  unfold relabel_static_env, permute_static_env, map_values. simpl. f_equal.
  rewrite !map_map. apply map_ext. intros [s a]. simpl.
  rewrite relabel_permute_static_value. reflexivity.
Qed.

Lemma relabel_permute_cont_value (c : cont_value) :
  relabel_cont_value r (permute_cont_value p c)
  = permute_cont_value p (relabel_cont_value r c).
Proof.
  induction c as [h vars conts recursive IH | k | c extra IH
                 | remaining remaining_arity return_arity return_to exn_to
                     IHreturn IHexn
                 | kinds return_to IHreturn_at]
    using cont_value_induction; simpl.
  - rewrite relabel_permute_env, (map_snd_commute_Forall _ _ _ _ conts IH).
    reflexivity.
  - reflexivity.
  - rewrite IH, (map_commute_by _ _ _ _ relabel_permute_value).
    reflexivity.
  - rewrite IHreturn, IHexn, (map_commute_by _ _ _ _ relabel_permute_value).
    reflexivity.
  - rewrite IHreturn_at. reflexivity.
Qed.

Lemma relabel_permute_cont_env (conts : cont_env) :
  relabel_cont_env r (permute_cont_env p conts)
  = permute_cont_env p (relabel_cont_env r conts).
Proof. apply map_snd_commute_by, relabel_permute_cont_value. Qed.

End Permute.

Theorem relabel_permute_state : relabel_permute_state_statement.
Proof.
  intros r p [e vars conts statics hp rd].
  unfold relabel_state, permute_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
         state_reads].
  rewrite relabel_permute_env, relabel_permute_cont_env,
    relabel_permute_static_env, relabel_permute_heap.
  reflexivity.
Qed.

(* ======================================================================== *)
(* What the action keeps                                                    *)
(* ======================================================================== *)

Theorem kind_of_relabel_value : kind_of_relabel_value_statement.
Proof. intros r [ | | | | | | | | ]; reflexivity. Qed.

Section Kept.

Variable r : static_renaming.

Lemma free_variables_of_relabel_simple (s : simple) :
  free_variables_of_simple (relabel_simple r s) = free_variables_of_simple s.
Proof. destruct s; reflexivity. Qed.

Lemma free_variables_of_relabel_simples (args : list simple) :
  free_variables_of_simples (map (relabel_simple r) args)
  = free_variables_of_simples args.
Proof.
  unfold free_variables_of_simples.
  induction args as [ | s args IH]; simpl; [ reflexivity | ].
  rewrite free_variables_of_relabel_simple, IH. reflexivity.
Qed.

Lemma free_variables_of_relabel_slot_simples
    (slots : list (value_slot * simple)) :
  free_variables_of_value_slots (relabel_slot_simples r slots)
  = free_variables_of_value_slots slots.
Proof.
  unfold free_variables_of_value_slots, relabel_slot_simples.
  induction slots as [ | [slot s] slots IH]; simpl; [ reflexivity | ].
  rewrite free_variables_of_relabel_simple, IH. reflexivity.
Qed.

Lemma free_variables_of_relabel_named (d : named) :
  free_variables_of_named (relabel_named r d) = free_variables_of_named d.
Proof.
  destruct d; simpl;
    rewrite ?free_variables_of_relabel_simple,
      ?free_variables_of_relabel_simples,
      ?free_variables_of_relabel_slot_simples;
    reflexivity.
Qed.

Lemma free_variables_of_relabel_static_const (const : static_const) :
  free_variables_of_static_const (relabel_static_const r const)
  = free_variables_of_static_const const.
Proof.
  destruct const; simpl;
    rewrite ?free_variables_of_relabel_simple,
      ?free_variables_of_relabel_simples,
      ?free_variables_of_relabel_slot_simples;
    reflexivity.
Qed.

Lemma exn_extra_simples_relabel (ap : apply_expr) :
  exn_extra_simples (relabel_apply r ap)
  = map (relabel_simple r) (exn_extra_simples ap).
Proof. unfold exn_extra_simples. simpl. rewrite !map_map. reflexivity. Qed.

Lemma free_variables_of_relabel_apply (ap : apply_expr) :
  free_variables_of_apply (relabel_apply r ap) = free_variables_of_apply ap.
Proof.
  unfold free_variables_of_apply. rewrite exn_extra_simples_relabel.
  simpl. rewrite !free_variables_of_relabel_simples.
  destruct (ap_callee ap) as [callee | ]; simpl;
    rewrite ?free_variables_of_relabel_simple; reflexivity.
Qed.

Lemma free_variables_of_relabel_apply_cont (ac : apply_cont) :
  free_variables_of_apply_cont (relabel_apply_cont r ac)
  = free_variables_of_apply_cont ac.
Proof.
  unfold free_variables_of_apply_cont. simpl.
  apply free_variables_of_relabel_simples.
Qed.

(* The free variables of a renamed term are those of the term. *)
Fixpoint free_variables_of_relabel_expr (e : expr) :
  free_variables_of_expr (relabel_expr r e) = free_variables_of_expr e
with free_variables_of_relabel_handler (h : continuation_handler) :
  free_variables_of_handler (relabel_handler r h)
  = free_variables_of_handler h
with free_variables_of_relabel_binding (binding : static_binding) :
  free_variables_of_binding (relabel_static_binding r binding)
  = free_variables_of_binding binding
with free_variables_of_relabel_code (c : code) :
  free_variables_of_code (relabel_code r c) = free_variables_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite free_variables_of_relabel_named,
        free_variables_of_relabel_expr.
      reflexivity.
    + rewrite free_variables_of_relabel_slot_simples,
        free_variables_of_relabel_expr.
      reflexivity.
    + rewrite free_variables_of_relabel_expr. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite free_variables_of_relabel_binding, IH. reflexivity.
    + rewrite free_variables_of_relabel_handler,
        free_variables_of_relabel_expr.
      reflexivity.
    + rewrite free_variables_of_relabel_expr. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite free_variables_of_relabel_handler, IH. reflexivity.
    + apply free_variables_of_relabel_apply.
    + apply free_variables_of_relabel_apply_cont.
    + rewrite free_variables_of_relabel_simple. f_equal.
      induction arms as [ | [i ac] arms IH]; simpl; [ reflexivity | ].
      rewrite free_variables_of_relabel_apply_cont, IH. reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite free_variables_of_relabel_expr. reflexivity.
  - destruct binding as [id c | id | s const]; simpl.
    + apply free_variables_of_relabel_code.
    + reflexivity.
    + apply free_variables_of_relabel_static_const.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite free_variables_of_relabel_expr. reflexivity.
Qed.

Lemma map_fst_relabel_handlers
    (handlers : list (continuation * continuation_handler)) :
  map fst (map (fun '(k, h) => (k, relabel_handler r h)) handlers)
  = map fst handlers.
Proof.
  induction handlers as [ | [k h] handlers IH]; simpl; [ reflexivity | ].
  rewrite IH. reflexivity.
Qed.

(* The free continuations of a renamed term are those of the term. *)
Fixpoint free_continuations_of_relabel_expr (e : expr) :
  free_continuations_of_expr (relabel_expr r e)
  = free_continuations_of_expr e
with free_continuations_of_relabel_handler (h : continuation_handler) :
  free_continuations_of_handler (relabel_handler r h)
  = free_continuations_of_handler h
with free_continuations_of_relabel_binding (binding : static_binding) :
  free_continuations_of_binding (relabel_static_binding r binding)
  = free_continuations_of_binding binding
with free_continuations_of_relabel_code (c : code) :
  free_continuations_of_code (relabel_code r c)
  = free_continuations_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + apply free_continuations_of_relabel_expr.
    + apply free_continuations_of_relabel_expr.
    + rewrite free_continuations_of_relabel_expr. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite free_continuations_of_relabel_binding, IH. reflexivity.
    + rewrite free_continuations_of_relabel_handler,
        free_continuations_of_relabel_expr.
      reflexivity.
    + rewrite map_fst_relabel_handlers, free_continuations_of_relabel_expr.
      do 2 f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite free_continuations_of_relabel_handler, IH. reflexivity.
    + reflexivity.
    + reflexivity.
    + induction arms as [ | [i ac] arms IH]; simpl; [ reflexivity | ].
      rewrite IH. reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply free_continuations_of_relabel_expr.
  - destruct binding as [id c | id | s const]; simpl.
    + apply free_continuations_of_relabel_code.
    + reflexivity.
    + reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite free_continuations_of_relabel_expr. reflexivity.
Qed.

(* The code of a renamed term is closed where that of the term is: the
   variables that code binds are read from the use of [my_closure] that
   its metadata states, which the action keeps. *)
Fixpoint code_closed_relabel (e : expr) :
  code_closed (relabel_expr r e) = code_closed e
with handler_code_closed_relabel (h : continuation_handler) :
  handler_code_closed (relabel_handler r h) = handler_code_closed h
with binding_code_closed_relabel (binding : static_binding) :
  binding_code_closed (relabel_static_binding r binding)
  = binding_code_closed binding
with code_is_closed_relabel (c : code) :
  code_is_closed (relabel_code r c) = code_is_closed c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + apply code_closed_relabel.
    + apply code_closed_relabel.
    + rewrite code_closed_relabel. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite binding_code_closed_relabel, IH. reflexivity.
    + rewrite handler_code_closed_relabel, code_closed_relabel.
      reflexivity.
    + rewrite code_closed_relabel. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite handler_code_closed_relabel, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply code_closed_relabel.
  - destruct binding as [id c | id | s const]; simpl; try reflexivity.
    apply code_is_closed_relabel.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite free_variables_of_relabel_expr,
      free_continuations_of_relabel_expr, code_closed_relabel.
    reflexivity.
Qed.

(* The binders of a renamed term are those of the term. *)
Fixpoint binders_distinct_relabel (e : expr) :
  binders_distinct (relabel_expr r e) = binders_distinct e
with handler_binders_distinct_relabel (h : continuation_handler) :
  handler_binders_distinct (relabel_handler r h) = handler_binders_distinct h
with binding_binders_distinct_relabel (binding : static_binding) :
  binding_binders_distinct (relabel_static_binding r binding)
  = binding_binders_distinct binding
with code_binders_distinct_relabel (c : code) :
  code_binders_distinct (relabel_code r c) = code_binders_distinct c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; try reflexivity.
    + apply binders_distinct_relabel.
    + rewrite binders_distinct_relabel. reflexivity.
    + rewrite binders_distinct_relabel. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite binding_binders_distinct_relabel, IH. reflexivity.
    + rewrite handler_binders_distinct_relabel, binders_distinct_relabel.
      reflexivity.
    + rewrite is_empty_map, map_fst_relabel_handlers,
        binders_distinct_relabel.
      f_equal. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite handler_binders_distinct_relabel, IH. reflexivity.
  - destruct h as [params metadata handler]. simpl.
    rewrite binders_distinct_relabel. reflexivity.
  - destruct binding as [id c | id | s const]; simpl; try reflexivity.
    apply code_binders_distinct_relabel.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite binders_distinct_relabel. reflexivity.
Qed.

End Kept.

Theorem relabel_free_names : relabel_free_names_statement.
Proof.
  intros r e.
  split;
    [ apply free_variables_of_relabel_expr
    | apply free_continuations_of_relabel_expr ].
Qed.

Theorem relabel_code_closed : relabel_code_closed_statement.
Proof. exact code_closed_relabel. Qed.

Theorem relabel_binders_distinct : relabel_binders_distinct_statement.
Proof. exact binders_distinct_relabel. Qed.

(* ======================================================================== *)
(* Reading through the action                                               *)
(* ======================================================================== *)

Theorem lookup_relabel_statics : lookup_relabel_statics_statement.
Proof.
  intros r [code values] s id. unfold relabel_static_env. simpl. split.
  - induction values as [ | [bound a] values IH]; simpl; [ reflexivity | ].
    rewrite relabel_symbol_eqb.
    destruct (Pos.eqb s bound); [ reflexivity | exact IH ].
  - induction code as [ | [bound c] code IH]; simpl; [ reflexivity | ].
    rewrite relabel_code_id_eqb.
    destruct (Pos.eqb id bound); [ reflexivity | exact IH ].
Qed.

Theorem lookup_relabel_env : lookup_relabel_env_statement.
Proof. intros r vars x. apply lookup_map_values. Qed.

Theorem lookup_relabel_heap : lookup_relabel_heap_statement.
Proof. intros r h l. apply lookup_map_values. Qed.

(* ======================================================================== *)
(* The imports                                                              *)
(* ======================================================================== *)

Theorem relabel_imports_statics : relabel_imports_statics_statement.
Proof.
  intros r imports Hfixed. unfold relabel_static_env, imports_statics.
  simpl. f_equal.
  induction imports as [ | [s c] imports IH]; simpl; [ reflexivity | ].
  rewrite (Hfixed s) by (left; reflexivity).
  rewrite IH; [ reflexivity | ].
  intros s' Hs'. apply Hfixed. right. exact Hs'.
Qed.

(* ======================================================================== *)
(* Alpha-equivalence                                                        *)
(* ======================================================================== *)

(* A context is renamed as a term is, the code that the hole is in
   included. *)
Fixpoint relabel_context (r : static_renaming) (c : context) : context :=
  match c with
  | Hole => Hole
  | Let_body x kind d body =>
    Let_body x kind (relabel_named r d) (relabel_context r body)
  | Let_set_of_closures_body bound_vars decls slots body =>
    Let_set_of_closures_body bound_vars (relabel_function_decls r decls)
      (relabel_slot_simples r slots) (relabel_context r body)
  | Let_static_body bindings body =>
    Let_static_body (map (relabel_static_binding r) bindings)
      (relabel_context r body)
  | Let_static_code before id params my_closure ret exn metadata code_body
      after body =>
    Let_static_code (map (relabel_static_binding r) before)
      (relabel_code_id r id) params my_closure ret exn
      (relabel_code_metadata r metadata) (relabel_context r code_body)
      (map (relabel_static_binding r) after) (relabel_expr r body)
  | Let_cont_non_recursive_body k h body =>
    Let_cont_non_recursive_body k (relabel_handler r h)
      (relabel_context r body)
  | Let_cont_non_recursive_handler k params metadata handler body =>
    Let_cont_non_recursive_handler k params metadata
      (relabel_context r handler) (relabel_expr r body)
  | Let_cont_recursive_body handlers body =>
    Let_cont_recursive_body
      (map (fun '(k, h) => (k, relabel_handler r h)) handlers)
      (relabel_context r body)
  | Let_cont_recursive_handler before k params metadata handler after body
    =>
    Let_cont_recursive_handler
      (map (fun '(k, h) => (k, relabel_handler r h)) before) k params
      metadata (relabel_context r handler)
      (map (fun '(k, h) => (k, relabel_handler r h)) after)
      (relabel_expr r body)
  end.

Lemma relabel_plug (r : static_renaming) (c : context) (e : expr) :
  relabel_expr r (plug c e) = plug (relabel_context r c) (relabel_expr r e).
Proof.
  induction c
    as [ | x kind d c IH | bound_vars decls slots c IH | bindings c IH
       | before id params my_closure ret exn metadata c IH after body
       | k h c IH | k params metadata c IH body | handlers c IH
       | before k params metadata c IH after body ];
    simpl; rewrite ?IH; try reflexivity.
  - rewrite map_app. simpl. rewrite IH. reflexivity.
  - rewrite map_app. simpl. rewrite IH. reflexivity.
Qed.

(* Each rule that renames by [s] becomes, under the action, the same
   rule for [s]: the action commutes with [s] and keeps what the rule
   asks of the term. *)
Theorem relabel_alpha_equivalent : relabel_alpha_equivalent_statement.
Proof.
  intros r e e' Halpha.
  induction Halpha
    as [ e | e e' _ IH | e e' e'' _ IH _ IH' | c e e' _ IH
       | s e Hclosed Hfixes | s x kind d body Hclosed Hfixes
       | s bound_vars decls slots body Hclosed Hfixes
       | s k h body Hclosed Hfixes
       | s k params metadata handler body Hclosed Hfixes
       | s before k params metadata handler after body Hclosed Hfixes
       | s before id c after body Hclosed ].
  - apply Alpha_refl.
  - apply Alpha_sym, IH.
  - exact (Alpha_trans _ _ _ IH IH').
  - rewrite !relabel_plug. apply Alpha_context, IH.
  - rewrite relabel_rename_expr_aux. apply Alpha_rename.
    + rewrite code_closed_relabel. exact Hclosed.
    + rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite relabel_rename_expr_aux. apply Alpha_let.
    + rewrite code_closed_relabel. exact Hclosed.
    + rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite relabel_rename_expr_aux. apply Alpha_let_set.
    + rewrite code_closed_relabel. exact Hclosed.
    + rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite relabel_rename_expr_aux. apply Alpha_let_cont.
    + rewrite code_closed_relabel. exact Hclosed.
    + rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite relabel_rename_expr_aux.
    refine (Alpha_handler s k params metadata (relabel_expr r handler)
              (relabel_expr r body) _ _).
    + rewrite code_closed_relabel. exact Hclosed.
    + cbn [free_variables_of_handler] in *.
      rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite !map_app. simpl. rewrite relabel_rename_expr_aux.
    refine (Alpha_recursive_handler s
              (map (fun '(k, h) => (k, relabel_handler r h)) before) k
              params metadata (relabel_expr r handler)
              (map (fun '(k, h) => (k, relabel_handler r h)) after)
              (relabel_expr r body) _ _).
    + rewrite code_closed_relabel. exact Hclosed.
    + cbn [free_variables_of_handler] in *.
      rewrite free_variables_of_relabel_expr,
        free_continuations_of_relabel_expr.
      exact Hfixes.
  - simpl. rewrite !map_app. simpl. rewrite relabel_rename_code.
    apply Alpha_code. rewrite code_is_closed_relabel. exact Hclosed.
Qed.
