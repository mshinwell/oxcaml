(* The statement of the join of one plain use
   ([nway_join_of_one_plain_use_statement], JoinOneUseStatement.v),
   computed on small inputs. This is no proof of the statement.

   For a fork and one use, [holds] says: the fork is plain, the use is
   plain, the model's join with the n-way join inside the meet answers
   a plain environment, and the join with the join that forgets inside
   the meet answers the same environment and the same analysis. The
   choices of the meet are [only_get_tag_of_blocks]; the test of the
   join is the compiler's; [plain_env] is that of Domain.v. *)
From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetGrammar
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetExamplesSpec
  FlambdaMeetChoicesSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetExamplesSpec FlambdaJoinTypesExamplesSpec Domain.
Import ListNotations.
Local Open Scope Z_scope.

Definition x : variable := 1%positive.
Definition y : variable := 2%positive.
Definition a : variable := 3%positive.
Definition p : variable := 4%positive.
Definition u : variable := 5%positive.
Definition v : variable := 6%positive.
Definition sym : symbol := 1%positive.
Definition naked_immediate : flambda_kind := Naked_number Kind_naked_immediate.

Definition define (tenv : Typing_env.t) (var : variable) (kind : flambda_kind)
    : Typing_env.t :=
  Typing_env.add_variable_definition tenv var kind Name_mode.normal.

(* An equation, with the n-way join inside the meet. *)
Definition add : add_equation_function :=
  model_add_equation Join_env.compiler_choices only_get_tag_of_blocks 5
    example_fuel.

Definition avoid : list variable := [x; y; a; p; u; v].

Definition inputs (fork : Typing_env.t) (cut_after : Scope.t)
    (use : Typing_env.t) : join_inputs unit :=
  {| source := fork; cut_after := cut_after; uses := [(tt, use)] |}.

(* The join of one use, with the n-way join inside the meet, and with
   the join that forgets. *)
Definition nway_answer (fork : Typing_env.t) (cut_after : Scope.t)
    (use : option Typing_env.t) : option (Typing_env.t * Analysis.t unit) :=
  let* use := use in
  model_join_with Join_env.compiler_choices 5 example_fuel
    (Meet.meet_expanded_head
       (model_join_scoped_envs Join_env.compiler_choices 5 example_fuel)
       only_get_tag_of_blocks (fuel_of_meet example_fuel))
    avoid (inputs fork cut_after use).

Definition beside_answer (fork : Typing_env.t) (cut_after : Scope.t)
    (use : option Typing_env.t) : option (Typing_env.t * Analysis.t unit) :=
  let* use := use in
  model_join_with Join_env.compiler_choices 5 example_fuel
    (Meet.meet_expanded_head forgetful_join only_get_tag_of_blocks
       (fuel_of_meet example_fuel))
    avoid (inputs fork cut_after use).

(* Whether the fork is plain, the use is plain, the answer is plain. *)
Definition plain_of (fork : Typing_env.t) (cut_after : Scope.t)
    (use : option Typing_env.t) : bool * option bool * option bool :=
  (plain_env fork, option_map plain_env use,
   option_map (fun answer => plain_env (fst answer))
     (nway_answer fork cut_after use)).

Definition holds (fork : Typing_env.t) (cut_after : Scope.t)
    (use : option Typing_env.t) : Prop :=
  plain_of fork cut_after use = (true, Some true, Some true)
  /\ nway_answer fork cut_after use = beside_answer fork cut_after use.

(* The fork that knows [x] and [y], values, and the scope after which
   the use is cut: that of the fork. *)
Definition fork : Typing_env.t :=
  define (define Typing_env.create x Value) y Value.
Definition at_fork (fork : Typing_env.t) : Scope.t :=
  Typing_env.current_scope fork.

(* ---- A symbol. ---- *)

(* The fork knows the symbol; in the use [x] is an alias of it. *)
Definition symbol_fork : Typing_env.t :=
  Typing_env.add_symbol_definition fork sym.
Definition symbol_use : option Typing_env.t :=
  add (Typing_env.increment_scope symbol_fork) (Name_var x)
    (alias_type_of Value (Symbol sym)).

Lemma a_symbol_of_the_fork :
  holds symbol_fork (at_fork symbol_fork) symbol_use.
Proof. split; vm_compute; reflexivity. Qed.

(* The use defines the symbol after the fork, and makes [x] an alias
   of it. The fork does not know the symbol, and neither join
   answers: the statement is silent. (The contract asks that the fork
   knows every symbol of the use.) *)
Definition new_symbol_use : option Typing_env.t :=
  add (Typing_env.add_symbol_definition (Typing_env.increment_scope fork) sym)
    (Name_var x) (alias_type_of Value (Symbol sym)).

Lemma a_symbol_of_the_use :
  plain_of fork (at_fork fork) new_symbol_use = (true, Some true, None)
  /\ beside_answer fork (at_fork fork) new_symbol_use = None.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- A parameter of the kind of any value. ---- *)

(* The fork is the environment before it with the parameter [p]
   defined. The use gives [p] a type: any immediate; the alias type of
   [x]; a type that is not null. *)
Definition param_fork : Typing_env.t := define fork p Value.

Definition param_use (ty : flambda_type) : option Typing_env.t :=
  add (Typing_env.increment_scope param_fork) (Name_var p) ty.

Lemma a_parameter :
  holds param_fork (at_fork param_fork) (param_use any_tagged_immediate)
  /\ holds param_fork (at_fork param_fork)
       (param_use (alias_type_of Value (Var x)))
  /\ holds param_fork (at_fork param_fork) (param_use any_non_null_value).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- A scope to cut after that is before the fork's. ---- *)

(* The fork has an equation of its own, one scope after the first:
   [x] is 0 or 1. The use makes [y] an alias of [x]. The cut is after
   the first scope, so the level cut from the use has both. *)
Definition scoped_fork : option Typing_env.t :=
  add (Typing_env.increment_scope fork) (Name_var x)
    (these_tagged_immediates [0; 1]).

Definition scoped_use : option Typing_env.t :=
  let* tenv := scoped_fork in
  add (Typing_env.increment_scope tenv) (Name_var y)
    (alias_type_of Value (Var x)).

Lemma an_earlier_scope :
  match scoped_fork with
  | Some tenv => holds tenv (at_fork fork) scoped_use
  | None => False
  end.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- A use that is bottom. ---- *)

Definition bottom_use : option Typing_env.t :=
  let* tenv :=
    add (Typing_env.increment_scope fork) (Name_var x)
      (this_tagged_immediate 0)
  in
  add tenv (Name_var x) (this_tagged_immediate 1).

Lemma a_bottom_use :
  option_map Typing_env.is_bottom bottom_use = Some true
  /\ holds fork (at_fork fork) bottom_use.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- A use with a relation: it is not plain. ---- *)

(* The use defines [u], a naked immediate that is the tag of [x]. The
   type of [u] names a relation, so the use is not plain, and the
   statement does not speak of it. No type of a name of the fork
   names [u]: the answer has not [u], and it is plain. The two joins
   answer the same. *)
Definition relation_use : option Typing_env.t :=
  add (define (Typing_env.increment_scope fork) u naked_immediate)
    (Name_var u) (get_tag_for_block (Name_var x)).

Lemma a_relation_of_the_use :
  plain_of fork (at_fork fork) relation_use = (true, Some false, Some true)
  /\ nway_answer fork (at_fork fork) relation_use
     = beside_answer fork (at_fork fork) relation_use.
Proof. split; vm_compute; reflexivity. Qed.

(* The fork knows [v], a naked immediate; the use says that [v] is the
   tag of [x]. The use is not plain, and the answer is not plain. The
   two joins answer the same. *)
Definition relation_fork : Typing_env.t := define fork v naked_immediate.

Definition relation_on_fork_use : option Typing_env.t :=
  add (Typing_env.increment_scope relation_fork) (Name_var v)
    (get_tag_for_block (Name_var x)).

Lemma a_relation_on_a_name_of_the_fork :
  plain_of relation_fork (at_fork relation_fork) relation_on_fork_use
  = (true, Some false, Some false)
  /\ nway_answer relation_fork (at_fork relation_fork) relation_on_fork_use
     = beside_answer relation_fork (at_fork relation_fork)
         relation_on_fork_use.
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions a_symbol_of_the_fork.
Print Assumptions a_symbol_of_the_use.
Print Assumptions a_parameter.
Print Assumptions an_earlier_scope.
Print Assumptions a_bottom_use.
Print Assumptions a_relation_of_the_use.
Print Assumptions a_relation_on_a_name_of_the_fork.
