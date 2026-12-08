(* The statement of the join of one plain use
   ([nway_join_of_one_plain_use_statement], JoinOneUseStatement.v),
   computed where THE USE STORES A SHAPE: the type
   [tagged_immediate_alias_to u], a variant with no block whose
   immediates are the alias type of the variable [u], which the use
   defines after the fork. This is no proof of the statement.

   The file is for the [flat] of Domain.v that has the clause for such
   a type (B2S's b2/nway-first-class-wide-29). The definitions are
   those of JoinOneUseLooks.v. Three forms of the use: [u] has no
   type of its own; [u] is an alias of a constant; [u] is an alias of
   an earlier variable. *)
From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetGrammar
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetExamplesSpec
  FlambdaMeetChoicesSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetExamplesSpec FlambdaTypeProject FlambdaTypeEqualSpec Domain
  JoinOneUseLooks.
Import ListNotations.
Local Open Scope Z_scope.

(* The shape is flat here. *)
Lemma the_shape_is_flat : flat (tagged_immediate_alias_to u) = true.
Proof. reflexivity. Qed.

(* The use defines [u], a naked immediate, and stores the shape of [u]
   on [x], a name of the fork. *)
Definition shape_use : option Typing_env.t :=
  add (define (Typing_env.increment_scope fork) u naked_immediate)
    (Name_var x) (tagged_immediate_alias_to u).

(* Then [u] is the naked immediate 1. *)
Definition shape_constant_use : option Typing_env.t :=
  let* tenv := shape_use in
  add tenv (Name_var u) (this_naked_immediate 1).

(* The fork knows [v], a naked immediate; the use makes [u] an alias
   of [v]. *)
Definition shape_fork : Typing_env.t := define fork v naked_immediate.

Definition shape_alias_use : option Typing_env.t :=
  let* tenv :=
    add (define (Typing_env.increment_scope shape_fork) u naked_immediate)
      (Name_var x) (tagged_immediate_alias_to u)
  in
  add tenv (Name_var u) (alias_type_of naked_immediate (Var v)).

(* What the answer has for [u]: whether it knows it; whether it knows
   it as a variable that may occur in terms; its type. And the type of
   [x]. *)
Definition of_u (answer : option (Typing_env.t * Analysis.t unit))
    : option
        (bool * bool * option flambda_type * option flambda_type) :=
  let* '(te, _) := answer in
  Some
    (Typing_env.mem None te (Name_var u),
     Typing_env.mem (Some Name_mode.normal) te (Name_var u),
     Typing_env.find te (Name_var u) None,
     Typing_env.find te (Name_var x) None).

(* The three forms: the statement holds. *)
Lemma a_stored_shape :
  holds fork (at_fork fork) shape_use
  /\ holds fork (at_fork fork) shape_constant_use
  /\ holds shape_fork (at_fork shape_fork) shape_alias_use.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* [u] has no type of its own: the answer has [u], in types only, with
   the unknown type, and [x] has the shape of [u]. *)
Lemma the_shape_brings_u_in :
  of_u (nway_answer fork (at_fork fork) shape_use)
  = Some
      (true, false, Some (unknown naked_immediate),
       Some (tagged_immediate_alias_to u)).
Proof. vm_compute. reflexivity. Qed.

(* [u] is the constant 1: the answer has [u], in types only, with the
   alias type of the constant, and [x] has the shape of [u]. *)
Lemma the_shape_with_a_constant :
  of_u (nway_answer fork (at_fork fork) shape_constant_use)
  = Some
      (true, false, Some (this_naked_immediate 1),
       Some (tagged_immediate_alias_to u)).
Proof. vm_compute. reflexivity. Qed.

(* [u] is an alias of [v]: the answer has [u], in types only, with the
   alias type of [v], and [x] has the shape of [u]. *)
Lemma the_shape_with_an_alias :
  of_u (nway_answer shape_fork (at_fork shape_fork) shape_alias_use)
  = Some
      (true, false, Some (alias_type_of naked_immediate (Var v)),
       Some (tagged_immediate_alias_to u)).
Proof. vm_compute. reflexivity. Qed.

(* The last phase of the join puts in the place of a variable that it
   removes the type of that variable. With one use it removes none,
   and the projection answers these flat types as they are. *)
Lemma the_projection_of_nothing :
  forallb
    (fun ty =>
       match project_variables_out [] (fun _ => None) ty with
       | Some ty' => type_eqb ty ty'
       | None => false
       end)
    [tagged_immediate_alias_to u; any_tagged_immediate;
     these_tagged_immediates [0; 1]; this_tagged_immediate 3;
     alias_type_of Value (Var x); alias_type_of Value (Symbol sym);
     unknown Value; bottom Value; any_non_null_value;
     unknown naked_immediate; these_naked_immediates [0; 1];
     this_naked_immediate 1; alias_type_of naked_immediate (Var v)]
  = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions the_shape_is_flat.
Print Assumptions the_projection_of_nothing.
Print Assumptions a_stored_shape.
Print Assumptions the_shape_brings_u_in.
Print Assumptions the_shape_with_a_constant.
Print Assumptions the_shape_with_an_alias.
