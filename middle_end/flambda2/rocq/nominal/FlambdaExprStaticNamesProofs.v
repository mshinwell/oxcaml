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


(* Proofs of the statements of FlambdaExprStaticNamesSpec.v. Nothing
   here needs review.

   Each law on terms goes by the mutual recursion on terms, handlers,
   static bindings and code that the lists and the actions are defined
   by, with an induction on each list of bindings and of handlers. Two
   renamings that relabel a term alike move its names alike because
   the lists of the term relabelled are the lists of the term,
   relabelled. A static variant at the names of a term is fixed by its
   renaming, which leaves the term as it is. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesVariantSpec
  FlambdaStaticNamesVariantProofs FlambdaExprStaticNamesSpec.
Import ListNotations.

Local Arguments symbols_of_simples : simpl never.
Local Arguments symbols_of_slot_simples : simpl never.

(* ======================================================================== *)
(* Two functions that agree on a list                                       *)
(* ======================================================================== *)

Section Agree.

Context {A B : Type}.

(* [f] and [g] give the same result at each element of [l]. *)
Definition agree_on (f g : A -> B) (l : list A) : Prop :=
  ∀ a : A, a ∈ l -> f a = g a.

Lemma agree_on_app (f g : A -> B) (l l' : list A) :
  agree_on f g (l ++ l') -> agree_on f g l ∧ agree_on f g l'.
Proof.
  intros Hagree. split; intros a Hin; apply Hagree, in_or_app; auto.
Qed.

Lemma agree_on_cons (f g : A -> B) (a : A) (l : list A) :
  agree_on f g (a :: l) -> f a = g a ∧ agree_on f g l.
Proof.
  intros Hagree. split; [ apply Hagree; left; reflexivity | ].
  intros a' Hin. apply Hagree. right. exact Hin.
Qed.

Lemma agree_on_flat_map {C : Type} (f g : A -> B) (h : C -> list A)
    (l : list C) (c : C) :
  agree_on f g (flat_map h l) -> c ∈ l -> agree_on f g (h c).
Proof.
  intros Hagree Hin a Ha. apply Hagree, in_flat_map. exists c. auto.
Qed.

(* Two functions that map a list to the same list agree on it. *)
Lemma agree_on_of_map_eq (f g : A -> B) (l : list A) :
  map f l = map g l -> agree_on f g l.
Proof.
  induction l as [ | a l IH]; simpl; intros Heq a' Hin; [ contradiction | ].
  injection Heq as Hhead Htail.
  destruct Hin as [<- | Hin]; [ exact Hhead | exact (IH Htail a' Hin) ].
Qed.

(* Two functions that agree on a list map it to the same list; so do
   their maps on the second or on the first component of a list of
   pairs. *)
Lemma map_agree (f g : A -> B) (l : list A) :
  agree_on f g l -> map f l = map g l.
Proof. intros Hagree. apply map_ext_in. exact Hagree. Qed.

Lemma map_snd_agree {K : Type} (f g : A -> B) (l : list (K * A)) :
  agree_on f g (map snd l) ->
  map (fun x => (fst x, f (snd x))) l = map (fun x => (fst x, g (snd x))) l.
Proof.
  intros Hagree. apply map_ext_in. intros x Hin.
  rewrite (Hagree (snd x) (in_map snd l x Hin)). reflexivity.
Qed.

Lemma map_fst_agree {C : Type} (f g : A -> B) (l : list (A * C)) :
  agree_on f g (map fst l) ->
  map (fun x => (f (fst x), snd x)) l = map (fun x => (g (fst x), snd x)) l.
Proof.
  intros Hagree. apply map_ext_in. intros x Hin.
  rewrite (Hagree (fst x) (in_map fst l x Hin)). reflexivity.
Qed.

End Agree.

Arguments agree_on : simpl never.

(* The components of a list of pairs mapped on one component. *)
Lemma map_snd_of_map_snd {K A B : Type} (f : A -> B) (l : list (K * A)) :
  map snd (map (fun x => (fst x, f (snd x))) l) = map f (map snd l).
Proof. rewrite !map_map. reflexivity. Qed.

Lemma map_fst_of_map_fst {A B C : Type} (f : A -> B) (l : list (A * C)) :
  map fst (map (fun x => (f (fst x), snd x)) l) = map f (map fst l).
Proof. rewrite !map_map. reflexivity. Qed.

(* A symbol that is a simple of a list is among the symbols of the
   list. *)
Lemma symbol_of_simples (sym : symbol) (args : list simple) :
  Symbol sym ∈ args -> sym ∈ symbols_of_simples args.
Proof.
  intros Hin. apply in_flat_map. exists (Symbol sym).
  split; [ exact Hin | left; reflexivity ].
Qed.

(* ======================================================================== *)
(* Two renamings that agree on the names of a term                          *)
(* ======================================================================== *)

Section Alike.

Variables r r' : static_renaming.

Local Abbreviation symbols_agree :=
  (agree_on (relabel_symbol r) (relabel_symbol r')).
Local Abbreviation ids_agree :=
  (agree_on (relabel_code_id r) (relabel_code_id r')).

Lemma relabel_simples_agree (args : list simple) :
  symbols_agree (symbols_of_simples args) ->
  agree_on (relabel_simple r) (relabel_simple r') args.
Proof.
  intros Hagree [x | sym | c] Hin; simpl; [ reflexivity | | reflexivity ].
  rewrite (Hagree sym (symbol_of_simples sym args Hin)). reflexivity.
Qed.

Lemma relabel_simple_alike (s : simple) :
  symbols_agree (symbols_of_simples [s]) ->
  relabel_simple r s = relabel_simple r' s.
Proof.
  intros Hagree. apply (relabel_simples_agree [s] Hagree). left.
  reflexivity.
Qed.

Lemma relabel_slot_simples_alike (slots : list (value_slot * simple)) :
  symbols_agree (symbols_of_slot_simples slots) ->
  relabel_slot_simples r slots = relabel_slot_simples r' slots.
Proof.
  intros Hagree. unfold relabel_slot_simples. apply map_snd_agree.
  exact (relabel_simples_agree (map snd slots) Hagree).
Qed.

Lemma relabel_function_decls_alike (decls : list (function_slot * code_id)) :
  ids_agree (map snd decls) ->
  relabel_function_decls r decls = relabel_function_decls r' decls.
Proof. unfold relabel_function_decls. apply map_snd_agree. Qed.

Lemma relabel_named_alike (d : named) :
  symbols_agree (symbols_of_named d) -> ids_agree (code_ids_of_named d) ->
  relabel_named r d = relabel_named r' d.
Proof.
  destruct d as [s | p args | code slots | slot decls slots | slot closure
                | from slot closure | from to closure];
    simpl; intros Hsymbols Hids.
  - rewrite (relabel_simple_alike s Hsymbols). reflexivity.
  - rewrite (map_agree _ _ args (relabel_simples_agree args Hsymbols)).
    reflexivity.
  - rewrite (relabel_slot_simples_alike slots Hsymbols),
      (proj1 (agree_on_cons _ _ _ _ Hids)).
    reflexivity.
  - rewrite (relabel_slot_simples_alike slots Hsymbols),
      (relabel_function_decls_alike decls Hids).
    reflexivity.
  - rewrite (relabel_simple_alike closure Hsymbols). reflexivity.
  - rewrite (relabel_simple_alike closure Hsymbols). reflexivity.
  - rewrite (relabel_simple_alike closure Hsymbols). reflexivity.
Qed.

Lemma relabel_static_const_alike (const : static_const) :
  symbols_agree (symbols_of_static_const const) ->
  ids_agree (code_ids_of_static_const const) ->
  relabel_static_const r const = relabel_static_const r' const.
Proof.
  destruct const
    as [code slots | slot closure_symbols decls slots | tag fields
       | contents | bytes | elements];
    simpl; intros Hsymbols Hids.
  - rewrite (relabel_slot_simples_alike slots Hsymbols),
      (proj1 (agree_on_cons _ _ _ _ Hids)).
    reflexivity.
  - destruct (agree_on_app _ _ _ _ Hsymbols) as [Hclosure_symbols Hslots].
    rewrite (map_snd_agree _ _ closure_symbols Hclosure_symbols),
      (relabel_slot_simples_alike slots Hslots),
      (relabel_function_decls_alike decls Hids).
    reflexivity.
  - rewrite (map_agree _ _ fields (relabel_simples_agree fields Hsymbols)).
    reflexivity.
  - rewrite (relabel_simple_alike contents Hsymbols). reflexivity.
  - reflexivity.
  - rewrite
      (map_agree _ _ elements (relabel_simples_agree elements Hsymbols)).
    reflexivity.
Qed.

Lemma relabel_apply_alike (ap : apply_expr) :
  symbols_agree (symbols_of_apply ap) -> ids_agree (code_ids_of_apply ap) ->
  relabel_apply r ap = relabel_apply r' ap.
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold symbols_of_apply, code_ids_of_apply, relabel_apply. simpl.
  intros Hsymbols Hids.
  destruct (agree_on_app _ _ _ _ Hsymbols) as [Hcallee Hrest].
  destruct (agree_on_app _ _ _ _ Hrest) as [Hargs Hextra].
  rewrite (map_agree _ _ args (relabel_simples_agree args Hargs)),
    (map_fst_agree _ _ extra (relabel_simples_agree (map fst extra) Hextra)).
  assert (Hcallee_alike :
    option_map (relabel_simple r) callee
    = option_map (relabel_simple r') callee).
  { destruct callee as [callee | ]; simpl; [ | reflexivity ].
    rewrite (relabel_simple_alike callee Hcallee). reflexivity. }
  rewrite Hcallee_alike.
  destruct kind as [code | | [code_ids | ]]; simpl in Hids |- *.
  - rewrite (proj1 (agree_on_cons _ _ _ _ Hids)). reflexivity.
  - reflexivity.
  - rewrite (map_agree _ _ code_ids Hids). reflexivity.
  - reflexivity.
Qed.

Lemma relabel_apply_cont_alike (ac : apply_cont) :
  symbols_agree (symbols_of_apply_cont ac) ->
  relabel_apply_cont r ac = relabel_apply_cont r' ac.
Proof.
  intros Hagree. unfold relabel_apply_cont.
  rewrite (map_agree _ _ _ (relabel_simples_agree (ac_args ac) Hagree)).
  reflexivity.
Qed.

Lemma relabel_code_metadata_alike (m : code_metadata) :
  ids_agree
    match cm_newer_version_of m with
    | Some older => [older]
    | None => []
    end ->
  relabel_code_metadata r m = relabel_code_metadata r' m.
Proof.
  destruct m as [pa ps ra rs tupled stub [older | ] used];
    unfold relabel_code_metadata; simpl; intros Hids; [ | reflexivity ].
  rewrite (proj1 (agree_on_cons _ _ _ _ Hids)). reflexivity.
Qed.

Fixpoint relabel_expr_alike_on (e : expr) :
  symbols_agree (symbols_of_expr e) -> ids_agree (code_ids_of_expr e) ->
  relabel_expr r e = relabel_expr r' e
with relabel_handler_alike (h : continuation_handler) :
  symbols_agree (symbols_of_handler h) ->
  ids_agree (code_ids_of_handler h) ->
  relabel_handler r h = relabel_handler r' h
with relabel_static_binding_alike (binding : static_binding) :
  symbols_agree (symbols_of_static_binding binding) ->
  ids_agree (code_ids_of_static_binding binding) ->
  relabel_static_binding r binding = relabel_static_binding r' binding
with relabel_code_alike (c : code) :
  symbols_agree (symbols_of_code c) -> ids_agree (code_ids_of_code c) ->
  relabel_code r c = relabel_code r' c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl; intros Hsymbols Hids.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hd Hbody].
      destruct (agree_on_app _ _ _ _ Hids) as [Hd_ids Hbody_ids].
      rewrite (relabel_named_alike d Hd Hd_ids),
        (relabel_expr_alike_on body Hbody Hbody_ids).
      reflexivity.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hslots Hbody].
      destruct (agree_on_app _ _ _ _ Hids) as [Hdecls Hbody_ids].
      rewrite (relabel_slot_simples_alike slots Hslots),
        (relabel_function_decls_alike decls Hdecls),
        (relabel_expr_alike_on body Hbody Hbody_ids).
      reflexivity.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hbindings Hbody].
      destruct (agree_on_app _ _ _ _ Hids) as [Hbindings_ids Hbody_ids].
      rewrite (relabel_expr_alike_on body Hbody Hbody_ids). f_equal.
      clear Hsymbols Hids Hbody Hbody_ids.
      induction bindings as [ | binding bindings IH]; simpl in *;
        [ reflexivity | ].
      destruct (agree_on_app _ _ _ _ Hbindings) as [Hbinding Hrest].
      destruct (agree_on_app _ _ _ _ Hbindings_ids)
        as [Hbinding_ids Hrest_ids].
      rewrite (relabel_static_binding_alike binding Hbinding Hbinding_ids),
        (IH Hrest Hrest_ids).
      reflexivity.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hh Hbody].
      destruct (agree_on_app _ _ _ _ Hids) as [Hh_ids Hbody_ids].
      rewrite (relabel_handler_alike h Hh Hh_ids),
        (relabel_expr_alike_on body Hbody Hbody_ids).
      reflexivity.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hhandlers Hbody].
      destruct (agree_on_app _ _ _ _ Hids) as [Hhandlers_ids Hbody_ids].
      rewrite (relabel_expr_alike_on body Hbody Hbody_ids). f_equal.
      clear Hsymbols Hids Hbody Hbody_ids.
      induction handlers as [ | [k h] handlers IH]; simpl in *;
        [ reflexivity | ].
      destruct (agree_on_app _ _ _ _ Hhandlers) as [Hh Hrest].
      destruct (agree_on_app _ _ _ _ Hhandlers_ids) as [Hh_ids Hrest_ids].
      rewrite (relabel_handler_alike h Hh Hh_ids), (IH Hrest Hrest_ids).
      reflexivity.
    + rewrite (relabel_apply_alike ap Hsymbols Hids). reflexivity.
    + rewrite (relabel_apply_cont_alike ac Hsymbols). reflexivity.
    + destruct (agree_on_app _ _ _ _ Hsymbols) as [Hscrutinee Harms].
      rewrite (relabel_simple_alike scrutinee Hscrutinee). f_equal.
      apply map_ext_in. intros [z ac] Hin. simpl.
      rewrite (relabel_apply_cont_alike ac); [ reflexivity | ].
      exact (agree_on_flat_map _ _ _ _ _ Harms Hin).
    + reflexivity.
  - destruct h as [params metadata handler]. simpl. intros Hsymbols Hids.
    rewrite (relabel_expr_alike_on handler Hsymbols Hids). reflexivity.
  - destruct binding as [id c | id | s const]; simpl; intros Hsymbols Hids.
    + destruct (agree_on_cons _ _ _ _ Hids) as [Hid Hc_ids].
      rewrite Hid, (relabel_code_alike c Hsymbols Hc_ids). reflexivity.
    + rewrite (proj1 (agree_on_cons _ _ _ _ Hids)). reflexivity.
    + destruct (agree_on_cons _ _ _ _ Hsymbols) as [Hs Hconst].
      rewrite Hs, (relabel_static_const_alike const Hconst Hids).
      reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    intros Hsymbols Hids.
    destruct (agree_on_app _ _ _ _ Hids) as [Hmetadata Hbody_ids].
    rewrite (relabel_code_metadata_alike metadata Hmetadata),
      (relabel_expr_alike_on body Hsymbols Hbody_ids).
    reflexivity.
Qed.

End Alike.

Theorem relabel_expr_extensional : relabel_expr_extensional_statement.
Proof. exact relabel_expr_alike_on. Qed.

Theorem relabel_expr_fixes : relabel_expr_fixes_statement.
Proof.
  intros r e Hsymbols Hids.
  transitivity (relabel_expr identity_static_renaming e);
    [ | apply relabel_expr_identity ].
  apply relabel_expr_alike_on; [ exact Hsymbols | exact Hids ].
Qed.

Theorem relabel_code_extensional : relabel_code_extensional_statement.
Proof. exact relabel_code_alike. Qed.

Theorem relabel_static_const_extensional :
  relabel_static_const_extensional_statement.
Proof. exact relabel_static_const_alike. Qed.

(* ======================================================================== *)
(* The lists of a term relabelled                                           *)
(* ======================================================================== *)

Section Relabelled.

Variable r : static_renaming.

Local Abbreviation f := (relabel_symbol r).
Local Abbreviation g := (relabel_code_id r).

Lemma symbols_of_relabel_simples (args : list simple) :
  symbols_of_simples (map (relabel_simple r) args)
  = map f (symbols_of_simples args).
Proof.
  unfold symbols_of_simples.
  induction args as [ | [x | s | c] args IH]; simpl; rewrite ?IH;
    reflexivity.
Qed.

Lemma symbols_of_relabel_simple (s : simple) :
  symbols_of_simples [relabel_simple r s] = map f (symbols_of_simples [s]).
Proof. exact (symbols_of_relabel_simples [s]). Qed.

Lemma symbols_of_relabel_slot_simples (slots : list (value_slot * simple)) :
  symbols_of_slot_simples (relabel_slot_simples r slots)
  = map f (symbols_of_slot_simples slots).
Proof.
  unfold symbols_of_slot_simples, relabel_slot_simples.
  rewrite (map_snd_of_map_snd (relabel_simple r)).
  apply symbols_of_relabel_simples.
Qed.

Lemma code_ids_of_relabel_function_decls
    (decls : list (function_slot * code_id)) :
  map snd (relabel_function_decls r decls) = map g (map snd decls).
Proof. apply map_snd_of_map_snd. Qed.

Lemma symbols_of_relabel_named (d : named) :
  symbols_of_named (relabel_named r d) = map f (symbols_of_named d).
Proof.
  destruct d; simpl;
    rewrite ?symbols_of_relabel_simple, ?symbols_of_relabel_simples,
      ?symbols_of_relabel_slot_simples;
    reflexivity.
Qed.

Lemma code_ids_of_relabel_named (d : named) :
  code_ids_of_named (relabel_named r d) = map g (code_ids_of_named d).
Proof.
  destruct d; simpl; rewrite ?code_ids_of_relabel_function_decls;
    reflexivity.
Qed.

Lemma symbols_of_relabel_static_const (const : static_const) :
  symbols_of_static_const (relabel_static_const r const)
  = map f (symbols_of_static_const const).
Proof.
  destruct const; simpl;
    rewrite ?map_app, ?(map_snd_of_map_snd f), ?symbols_of_relabel_simple,
      ?symbols_of_relabel_simples, ?symbols_of_relabel_slot_simples;
    reflexivity.
Qed.

Lemma code_ids_of_relabel_static_const (const : static_const) :
  code_ids_of_static_const (relabel_static_const r const)
  = map g (code_ids_of_static_const const).
Proof.
  destruct const; simpl; rewrite ?code_ids_of_relabel_function_decls;
    reflexivity.
Qed.

Lemma symbols_of_relabel_apply (ap : apply_expr) :
  symbols_of_apply (relabel_apply r ap) = map f (symbols_of_apply ap).
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold symbols_of_apply, relabel_apply. simpl.
  rewrite !map_app, (map_fst_of_map_fst (relabel_simple r)),
    !symbols_of_relabel_simples.
  destruct callee as [callee | ]; simpl;
    rewrite ?symbols_of_relabel_simple; reflexivity.
Qed.

Lemma code_ids_of_relabel_apply (ap : apply_expr) :
  code_ids_of_apply (relabel_apply r ap) = map g (code_ids_of_apply ap).
Proof.
  destruct ap as [callee [code | | [code_ids | ]] args k exn extra args_arity
                    return_arity];
    reflexivity.
Qed.

Lemma symbols_of_relabel_apply_cont (ac : apply_cont) :
  symbols_of_apply_cont (relabel_apply_cont r ac)
  = map f (symbols_of_apply_cont ac).
Proof. apply symbols_of_relabel_simples. Qed.

Fixpoint symbols_of_relabel_expr_aux (e : expr) :
  symbols_of_expr (relabel_expr r e) = map f (symbols_of_expr e)
with symbols_of_relabel_handler (h : continuation_handler) :
  symbols_of_handler (relabel_handler r h) = map f (symbols_of_handler h)
with symbols_of_relabel_static_binding (binding : static_binding) :
  symbols_of_static_binding (relabel_static_binding r binding)
  = map f (symbols_of_static_binding binding)
with symbols_of_relabel_code (c : code) :
  symbols_of_code (relabel_code r c) = map f (symbols_of_code c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite map_app, symbols_of_relabel_named, symbols_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, symbols_of_relabel_slot_simples,
        symbols_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, symbols_of_relabel_expr_aux. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite map_app, symbols_of_relabel_static_binding, IH. reflexivity.
    + rewrite map_app, symbols_of_relabel_handler,
        symbols_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, symbols_of_relabel_expr_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite map_app, symbols_of_relabel_handler, IH. reflexivity.
    + apply symbols_of_relabel_apply.
    + apply symbols_of_relabel_apply_cont.
    + rewrite map_app, symbols_of_relabel_simple. f_equal.
      induction arms as [ | [z ac] arms IH]; simpl; [ reflexivity | ].
      rewrite map_app, IH. f_equal. apply symbols_of_relabel_apply_cont.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply symbols_of_relabel_expr_aux.
  - destruct binding as [id c | id | s const]; simpl.
    + apply symbols_of_relabel_code.
    + reflexivity.
    + rewrite symbols_of_relabel_static_const. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    apply symbols_of_relabel_expr_aux.
Qed.

Fixpoint code_ids_of_relabel_expr_aux (e : expr) :
  code_ids_of_expr (relabel_expr r e) = map g (code_ids_of_expr e)
with code_ids_of_relabel_handler (h : continuation_handler) :
  code_ids_of_handler (relabel_handler r h) = map g (code_ids_of_handler h)
with code_ids_of_relabel_static_binding (binding : static_binding) :
  code_ids_of_static_binding (relabel_static_binding r binding)
  = map g (code_ids_of_static_binding binding)
with code_ids_of_relabel_code (c : code) :
  code_ids_of_code (relabel_code r c) = map g (code_ids_of_code c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite map_app, code_ids_of_relabel_named,
        code_ids_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, code_ids_of_relabel_function_decls,
        code_ids_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, code_ids_of_relabel_expr_aux. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite map_app, code_ids_of_relabel_static_binding, IH. reflexivity.
    + rewrite map_app, code_ids_of_relabel_handler,
        code_ids_of_relabel_expr_aux.
      reflexivity.
    + rewrite map_app, code_ids_of_relabel_expr_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite map_app, code_ids_of_relabel_handler, IH. reflexivity.
    + apply code_ids_of_relabel_apply.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply code_ids_of_relabel_expr_aux.
  - destruct binding as [id c | id | s const]; simpl.
    + rewrite code_ids_of_relabel_code. reflexivity.
    + reflexivity.
    + apply code_ids_of_relabel_static_const.
  - destruct c as [params my_closure ret exn metadata body].
    destruct metadata as [pa ps ra rs tupled stub [older | ] used]; simpl;
      rewrite code_ids_of_relabel_expr_aux; reflexivity.
Qed.

End Relabelled.

Theorem symbols_of_relabel_expr : symbols_of_relabel_expr_statement.
Proof. exact symbols_of_relabel_expr_aux. Qed.

Theorem code_ids_of_relabel_expr : code_ids_of_relabel_expr_statement.
Proof. exact code_ids_of_relabel_expr_aux. Qed.

Theorem relabel_expr_alike : relabel_expr_alike_statement.
Proof.
  intros r r' e Heq.
  assert (Hsymbols :
    map (relabel_symbol r) (symbols_of_expr e)
    = map (relabel_symbol r') (symbols_of_expr e)).
  { rewrite <- !symbols_of_relabel_expr_aux, Heq. reflexivity. }
  assert (Hids :
    map (relabel_code_id r) (code_ids_of_expr e)
    = map (relabel_code_id r') (code_ids_of_expr e)).
  { rewrite <- !code_ids_of_relabel_expr_aux, Heq. reflexivity. }
  split;
    [ exact (agree_on_of_map_eq _ _ _ Hsymbols)
    | exact (agree_on_of_map_eq _ _ _ Hids) ].
Qed.

(* ======================================================================== *)
(* The lists of a term renamed                                              *)
(* ======================================================================== *)

Section Renamed.

Variable rho : renaming.

Lemma symbols_of_rename_simples (args : list simple) :
  symbols_of_simples (map (rename_simple rho) args) = symbols_of_simples args.
Proof.
  unfold symbols_of_simples.
  induction args as [ | [x | s | c] args IH]; simpl; rewrite ?IH;
    reflexivity.
Qed.

Lemma symbols_of_rename_simple (s : simple) :
  symbols_of_simples [rename_simple rho s] = symbols_of_simples [s].
Proof. exact (symbols_of_rename_simples [s]). Qed.

Lemma symbols_of_rename_slot_simples (slots : list (value_slot * simple)) :
  symbols_of_slot_simples
    (map (fun slot => (fst slot, rename_simple rho (snd slot))) slots)
  = symbols_of_slot_simples slots.
Proof.
  unfold symbols_of_slot_simples.
  rewrite (map_snd_of_map_snd (rename_simple rho)).
  apply symbols_of_rename_simples.
Qed.

Lemma symbols_of_rename_named (d : named) :
  symbols_of_named (rename_named rho d) = symbols_of_named d.
Proof.
  destruct d; simpl;
    rewrite ?symbols_of_rename_simple, ?symbols_of_rename_simples,
      ?symbols_of_rename_slot_simples;
    reflexivity.
Qed.

Lemma code_ids_of_rename_named (d : named) :
  code_ids_of_named (rename_named rho d) = code_ids_of_named d.
Proof. destruct d; reflexivity. Qed.

Lemma symbols_of_rename_static_const (const : static_const) :
  symbols_of_static_const (rename_static_const rho const)
  = symbols_of_static_const const.
Proof.
  destruct const; simpl;
    rewrite ?symbols_of_rename_simple, ?symbols_of_rename_simples,
      ?symbols_of_rename_slot_simples;
    reflexivity.
Qed.

Lemma code_ids_of_rename_static_const (const : static_const) :
  code_ids_of_static_const (rename_static_const rho const)
  = code_ids_of_static_const const.
Proof. destruct const; reflexivity. Qed.

Lemma symbols_of_rename_apply (ap : apply_expr) :
  symbols_of_apply (rename_apply rho ap) = symbols_of_apply ap.
Proof.
  destruct ap as [callee kind args k exn extra args_arity return_arity].
  unfold symbols_of_apply, rename_apply. simpl.
  rewrite (map_fst_of_map_fst (rename_simple rho)),
    !symbols_of_rename_simples.
  destruct callee as [callee | ]; simpl;
    rewrite ?symbols_of_rename_simple; reflexivity.
Qed.

Lemma symbols_of_rename_apply_cont (ac : apply_cont) :
  symbols_of_apply_cont (rename_apply_cont rho ac) = symbols_of_apply_cont ac.
Proof. apply symbols_of_rename_simples. Qed.

Fixpoint symbols_of_rename_expr_aux (e : expr) :
  symbols_of_expr (rename_expr rho e) = symbols_of_expr e
with symbols_of_rename_handler (h : continuation_handler) :
  symbols_of_handler (rename_handler rho h) = symbols_of_handler h
with symbols_of_rename_static_binding (binding : static_binding) :
  symbols_of_static_binding (rename_static_binding rho binding)
  = symbols_of_static_binding binding
with symbols_of_rename_code (c : code) :
  symbols_of_code (rename_code rho c) = symbols_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite symbols_of_rename_named, symbols_of_rename_expr_aux.
      reflexivity.
    + rewrite symbols_of_rename_slot_simples, symbols_of_rename_expr_aux.
      reflexivity.
    + rewrite symbols_of_rename_expr_aux. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite symbols_of_rename_static_binding, IH. reflexivity.
    + rewrite symbols_of_rename_handler, symbols_of_rename_expr_aux.
      reflexivity.
    + rewrite symbols_of_rename_expr_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite symbols_of_rename_handler, IH. reflexivity.
    + apply symbols_of_rename_apply.
    + apply symbols_of_rename_apply_cont.
    + rewrite symbols_of_rename_simple. f_equal.
      induction arms as [ | [z ac] arms IH]; simpl; [ reflexivity | ].
      rewrite IH. f_equal. apply symbols_of_rename_apply_cont.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply symbols_of_rename_expr_aux.
  - destruct binding as [id c | id | s const]; simpl.
    + apply symbols_of_rename_code.
    + reflexivity.
    + rewrite symbols_of_rename_static_const. reflexivity.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    apply symbols_of_rename_expr_aux.
Qed.

Fixpoint code_ids_of_rename_expr_aux (e : expr) :
  code_ids_of_expr (rename_expr rho e) = code_ids_of_expr e
with code_ids_of_rename_handler (h : continuation_handler) :
  code_ids_of_handler (rename_handler rho h) = code_ids_of_handler h
with code_ids_of_rename_static_binding (binding : static_binding) :
  code_ids_of_static_binding (rename_static_binding rho binding)
  = code_ids_of_static_binding binding
with code_ids_of_rename_code (c : code) :
  code_ids_of_code (rename_code rho c) = code_ids_of_code c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      simpl.
    + rewrite code_ids_of_rename_named, code_ids_of_rename_expr_aux.
      reflexivity.
    + rewrite code_ids_of_rename_expr_aux. reflexivity.
    + rewrite code_ids_of_rename_expr_aux. f_equal.
      induction bindings as [ | binding bindings IH]; simpl;
        [ reflexivity | ].
      rewrite code_ids_of_rename_static_binding, IH. reflexivity.
    + rewrite code_ids_of_rename_handler, code_ids_of_rename_expr_aux.
      reflexivity.
    + rewrite code_ids_of_rename_expr_aux. f_equal.
      induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite code_ids_of_rename_handler, IH. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - destruct h as [params metadata handler]. simpl.
    apply code_ids_of_rename_expr_aux.
  - destruct binding as [id c | id | s const]; simpl.
    + rewrite code_ids_of_rename_code. reflexivity.
    + reflexivity.
    + apply code_ids_of_rename_static_const.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    rewrite code_ids_of_rename_expr_aux. reflexivity.
Qed.

End Renamed.

Theorem symbols_of_rename_expr : symbols_of_rename_expr_statement.
Proof. exact symbols_of_rename_expr_aux. Qed.

Theorem code_ids_of_rename_expr : code_ids_of_rename_expr_statement.
Proof. exact code_ids_of_rename_expr_aux. Qed.

(* ======================================================================== *)
(* A static variant at the names of the term                                *)
(* ======================================================================== *)

Theorem static_variant_own_names : static_variant_own_names_statement.
Proof.
  intros e e'. split.
  - intros (r & Hsymbols & Hids & Halpha).
    rewrite (relabel_expr_fixes r e Hsymbols Hids) in Halpha. exact Halpha.
  - apply alpha_equivalent_static_variant.
Qed.
