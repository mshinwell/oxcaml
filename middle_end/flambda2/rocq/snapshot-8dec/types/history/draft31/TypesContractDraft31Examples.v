(* A DRAFT, in scratch, number 31: ten examples for the witness of
   TypesContractDraft31Model.v.

   Nothing here is in the tree. The first example is a join of two uses
   that are made with the witness's own functions: every premise of
   [law_join_unrestricted], the law of the join with no domain, holds
   of it, the folds report a variable, and so the law gives a valuation
   in which the variable holds its value at the use; the value of the
   argument is had from the laws too. The other examples take the laws
   in their domains only.
   The second example runs the witness on two arms of a [Switch] of the
   model (FlambdaJoinInTermsSpec.v): the folds report a variable that
   the join made, with a definition at both uses. The third example is
   of the laws of the first class: the type of an argument is met with
   the type that a binder gives, in an environment made with [create]
   and [add_symbol_definition], and a value of the argument keeps the
   type answered; the laws of what is plain give that the meet is in
   its domain, and the law of one kind that the two types are of one
   kind. It shows also that the witness's type from a binder
   holds a value that is not of what the binder states. The fourth
   example is of the type of one number: a variable is defined, the
   equation "is the tagged immediate 3" is added on it, and the type of
   the variable in a term is asked. The laws give that the simple
   answered has the value 3, and that the variable is the only one that
   may occur in terms, whatever form the environment has; and that
   the variable is the only name that the environment has. The fifth
   example is a continuation with one use that binds a variable after
   the fork and passes it as the argument: the laws of the second class
   give that the inputs of the join fit, and that the handler's
   environment admits a valuation, valued in it, in which the parameter
   holds the value of the argument; that the folds report nothing; and
   that the three calls that Simplify makes on that environment before
   it goes into the handler keep both. The equation on the parameter is
   in its domain, since the parameter has no type yet, and the join is
   in its domain, since the laws of what is plain give that the fork
   and the use are plain; the handler's environment is plain, and has
   no variable but those of the fork and of the use. Every fact of it
   but that the calls return is from the laws. The sixth example is a
   join of two uses of the model's own, of which the second lacks a
   variable that the join brings in from the first: the law of the join
   with no domain does not apply
   there. The seventh example is a parameter whose binder states a
   subkind: the type that the binder gives is met with the alias type
   of the argument, the type answered is given to the parameter, and a
   variable is defined after. The laws of the second class give that
   every valuation that the last environment admits gives the parameter
   the value of its argument, and that the environment of the handler
   has no variable that was not there before the meet. The eighth
   example is a handler with two parameters: both are defined, and then
   each is given the alias type of the argument. The laws give that
   each of the two equations is in its domain, with no premise on what
   is plain: the environment has given the parameter no type. The
   ninth example is a [Let] of a simple: the laws give that the
   variable of the [Let] is not the simple answered for it later. The
   tenth example is [let u = %untag_imm o], an arm of a [Switch] on u,
   and [let x = %tag_imm u]: where o is the tagged immediate 5, the
   laws give that the environment after the first [Let] admits a
   valuation in which u is the naked immediate 5, that the arm of 5
   is not bottom, and that x holds the value of o again; and
   [let x = %tag_imm 7] of a naked constant. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeCreatorsSpec
  FlambdaTypeCreatorsProofs FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvProofs FlambdaMeetSatisfiedLaws FlambdaMeetScopesProofs
  FlambdaMeetExamplesSpec
  FlambdaTypingEnvFitsSpec FlambdaTypingEnvFitsProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinInTermsSpec FlambdaJoinRepairSpec
  FlambdaJoinBroughtInEmptySpec TypesContractDraft31Spec
  TypesContractDraft31Model.
Import ListNotations.

Module Constants.

(* ======================================================================== *)
(* A join of two constants                                                  *)
(* ======================================================================== *)

Definition x : variable := 1%positive.
Definition k : flambda_kind := Naked_number Kind_naked_immediate.
Definition fuel : nat := 20.
Definition join_fuel : fuels :=
  {| fuel_of_env := 20; fuel_of_types := 20; fuel_of_meet := 20 |}.

(* The witness, at these fuels, the repaired test of the join and the
   depth 5, with numbers for the identifiers of the uses, at the width
   of 64 bits. *)
Definition F : Contract.functions :=
  forgetful_functions fuel nat Join_env.repaired_choices 5 join_fuel
    Contract.Width_sixty_four.

Definition M : Contract.meaning F :=
  forgetful_meaning fuel nat Join_env.repaired_choices 5 join_fuel
    Contract.Width_sixty_four.

(* The fork has the variable [x], a naked immediate. A use is the fork
   one scope further, where [x] is a constant. *)
Definition fork : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create x k Name_mode.normal.

Definition base : Typing_env.t := Typing_env.increment_scope fork.

Definition constant_type (i : Z) : flambda_type :=
  alias_type_of k (Const (Naked_immediate i)).

Definition use_of (i : Z) : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices fuel base
      (Name_var x) (constant_type i)
  with
  | Some use => use
  | None => base
  end.

Definition us : list (Typing_env.t * nat) :=
  [(use_of 0, 0%nat); (use_of 1, 1%nat)].

Definition scope : Scope.t := Typing_env.current_scope fork.

(* What the join answers. *)
Definition answer : option (Typing_env.t * option (Analysis.t nat)) :=
  model_cut_and_n_way_join forgetful_join repaired_choices fuel nat
    Join_env.repaired_choices 5 join_fuel fork scope us.

Definition target : Typing_env.t :=
  match answer with
  | Some (te', _) => te'
  | None => fork
  end.

Definition the_analysis : Analysis.t nat :=
  match answer with
  | Some (_, Some a) => a
  | Some (_, None) | None => Analysis.empty
  end.

(* What the folds report: [x], with the two constants. *)
Definition report : list (name * flambda_kind * list (nat * simple)) :=
  [(Name_var x, k,
    [(1%nat, Const (Naked_immediate 1)); (0%nat, Const (Naked_immediate 0))])].

(* The laws of the witness, and its laws with no domain. *)
Lemma slices : Contract.first_slice F M /\ Contract.join_slice F M.
Proof.
  exact (forgetful_slices fuel nat Join_env.repaired_choices 5 join_fuel
           Contract.Width_sixty_four).
Qed.

Lemma unrestricted : Contract.unrestricted_slice F M.
Proof.
  exact (forgetful_unrestricted fuel nat Join_env.repaired_choices 5
           join_fuel Contract.Width_sixty_four).
Qed.

(* ----- The calls return. ------------------------------------------------- *)

Lemma use_added (i : Z) :
  i = 0%Z \/ i = 1%Z ->
  Contract.add_equation F base (Name_var x) (constant_type i) (use_of i).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.

Lemma join_returns
    : Contract.cut_and_n_way_join F fork scope us (target, Some the_analysis).
Proof. vm_compute. reflexivity. Qed.

Lemma test_answers_true
    : Contract.kept_defined_at_uses F fork scope us the_analysis true.
Proof. vm_compute. reflexivity. Qed.

Lemma folds_report : Contract.created_at_join F the_analysis report.
Proof. vm_compute. reflexivity. Qed.

(* ----- The environments have the invariant. ------------------------------ *)

Lemma fork_fits : typing_env_fits fork.
Proof.
  destruct (Contract.slice_create F M (proj1 slices) Typing_env.create
              eq_refl) as (Hcreate & _).
  assert (Hfresh : ~ Contract.knows M Typing_env.create (Name_var x))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  exact (proj1 (Contract.slice_add_variable F M (proj1 slices)
                  Typing_env.create fork x k empty_static_env []
                  (Value_const (Naked_immediate 0)) Hcreate Hfresh eq_refl)).
Qed.

Lemma base_fits : typing_env_fits base.
Proof. exact (increment_scope_fits fork fork_fits). Qed.

Lemma constant_type_fits (i : Z) : type_fits base (constant_type i).
Proof.
  apply (type_fits_alias base (kind_of_const (Naked_immediate i))
           (Const (Naked_immediate i))); reflexivity.
Qed.

Lemma x_is_a_naked_immediate : simple_of_kind base (Var x) k.
Proof. eexists. vm_compute. reflexivity. Qed.

Lemma use_fits (i : Z) : i = 0%Z \/ i = 1%Z -> typing_env_fits (use_of i).
Proof.
  intros Hi.
  exact (proj1 (Contract.slice_add_equation_keeps F M (proj1 slices) base
                  (use_of i) (Name_var x) (constant_type i) k base_fits
                  (constant_type_fits i) eq_refl x_is_a_naked_immediate
                  (use_added i Hi))).
Qed.

(* ----- The names of the environments. ------------------------------------ *)

Lemma use_knows_x_only (i : Z) (y : variable) :
  i = 0%Z \/ i = 1%Z ->
  Typing_env.mem None (use_of i) (Name_var y) = true -> y = x.
Proof.
  intros Hi Hy.
  pose proof (proj2 (variables_of_env_knows (use_of i) y) Hy) as Hin.
  destruct Hi as [-> | ->]; vm_compute in Hin;
    repeat (destruct Hin as [Hin | Hin]; [ symmetry; exact Hin | ]);
    destruct Hin.
Qed.

Lemma fork_knows_x_only (y : variable) :
  Typing_env.mem None fork (Name_var y) = true -> y = x.
Proof.
  intros Hy.
  pose proof (proj2 (variables_of_env_knows fork y) Hy) as Hin.
  vm_compute in Hin.
  repeat (destruct Hin as [Hin | Hin]; [ symmetry; exact Hin | ]).
  destruct Hin.
Qed.

Lemma use_knows_x (i : Z) :
  i = 0%Z \/ i = 1%Z -> Typing_env.mem None (use_of i) (Name_var x) = true.
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.

Lemma no_symbol (te : Typing_env.t) (sym : symbol) :
  Typing_env.defined_symbols te = [] ->
  Typing_env.mem None te (Name_symbol sym) = false.
Proof. intros Hnone. cbn. rewrite Hnone. reflexivity. Qed.

Lemma use_has_no_symbol (i : Z) (sym : symbol) :
  i = 0%Z \/ i = 1%Z ->
  Typing_env.mem None (use_of i) (Name_symbol sym) = false.
Proof.
  intros [-> | ->]; apply no_symbol; vm_compute; reflexivity.
Qed.

Lemma fork_has_no_symbol (sym : symbol) :
  Typing_env.mem None fork (Name_symbol sym) = false.
Proof. apply no_symbol. vm_compute. reflexivity. Qed.

(* ----- The inputs of the law of the values. ------------------------------ *)

Lemma fork_knows_x : Typing_env.mem None fork (Name_var x) = true.
Proof. vm_compute. reflexivity. Qed.

(* A use is joinable with the fork, by the law that says what makes it
   so. *)
Lemma use_is_joinable (i : Z) :
  i = 0%Z \/ i = 1%Z -> Contract.joinable M fork scope (use_of i).
Proof.
  intros Hi.
  apply (Contract.slice_joinable F M (proj2 slices) fork (use_of i) scope
           fork_fits (use_fits i Hi)).
  - intros sym Hsym.
    change (Typing_env.mem None (use_of i) (Name_symbol sym) = true) in Hsym.
    rewrite (use_has_no_symbol i sym Hi) in Hsym. discriminate Hsym.
  - intros n kind Hn Hkind. destruct n as [y | sym].
    + destruct Hkind as [ty Hfind].
      rewrite (use_knows_x_only i y Hi Hn) in Hfind |- *.
      destruct Hi as [-> | ->];
        (destruct kind as [ | [] | | ]; vm_compute in Hfind;
         try discriminate Hfind; eexists; vm_compute; reflexivity).
    + change (Typing_env.mem None (use_of i) (Name_symbol sym) = true) in Hn.
      rewrite (use_has_no_symbol i sym Hi) in Hn. discriminate Hn.
Qed.

Lemma in_us (use : Typing_env.t) (id : nat) :
  In (use, id) us -> exists i : Z, (i = 0%Z \/ i = 1%Z) /\ use = use_of i.
Proof.
  intros [Heq | [Heq | []]]; injection Heq as <- _.
  - exists 0%Z. split; [ left; reflexivity | reflexivity ].
  - exists 1%Z. split; [ right; reflexivity | reflexivity ].
Qed.

Lemma inputs_fit : Contract.join_inputs_fit F M fork scope us.
Proof.
  split; [ exact fork_fits | ]. split.
  - repeat constructor; cbn; intuition discriminate.
  - intros use id Huse. destruct (in_us use id Huse) as (i & Hi & ->).
    split; [ exact (use_fits i Hi) | exact (use_is_joinable i Hi) ].
Qed.

(* The fork has every variable that a use has, so the join brings no
   variable in. *)
Lemma nothing_brought_in (use : Typing_env.t)
    : Contract.brought_in_known F M fork target use us.
Proof.
  apply Contract.brought_in_known_of_fork.
  intros other id y Hother Hy. destruct (in_us other id Hother)
    as (i & Hi & ->).
  change (Typing_env.mem None (use_of i) (Name_var y) = true) in Hy.
  rewrite (use_knows_x_only i y Hi Hy). exact fork_knows_x.
Qed.

(* ----- A valuation of the use of the constant 0. ------------------------- *)

Definition valuation0 : env := [(x, Value_const (Naked_immediate 0))].

Lemma statics_are_valid : statics_valid empty_static_env.
Proof. constructor. Qed.

Lemma fork_admits_valuation0
    : Contract.admits M empty_static_env valuation0 fork.
Proof.
  destruct (Contract.slice_create F M (proj1 slices) Typing_env.create
              eq_refl) as (Hcreate & Hadmits & _).
  assert (Hfresh : ~ Contract.knows M Typing_env.create (Name_var x))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (Contract.slice_add_variable F M (proj1 slices) Typing_env.create
              fork x k empty_static_env [] (Value_const (Naked_immediate 0))
              Hcreate Hfresh eq_refl) as (_ & _ & _ & _ & _ & Hadd).
  exact (Hadd (Hadmits empty_static_env [] statics_are_valid) eq_refl).
Qed.

(* Every premise of [law_join_unrestricted] holds, at the use of the
   constant 0, of some valuation. *)
Theorem premises_of_unrestricted_join_hold :
  exists valuation : env,
    Contract.join_inputs_fit F M fork scope us
    /\ Contract.cut_and_n_way_join F fork scope us (target, Some the_analysis)
    /\ Contract.kept_defined_at_uses F fork scope us the_analysis true
    /\ Contract.created_at_join F the_analysis report
    /\ In (use_of 0, 0%nat) us
    /\ Contract.brought_in_known F M fork target (use_of 0) us
    /\ statics_valid empty_static_env
    /\ Contract.admits M empty_static_env valuation (use_of 0)
    /\ Contract.admits M empty_static_env valuation fork
    /\ Contract.valued F M empty_static_env valuation (use_of 0)
    /\ Contract.valued F M empty_static_env valuation fork.
Proof.
  assert (Hbase : Contract.admits M empty_static_env valuation0 base).
  { split; [ | exact statics_are_valid ].
    exact (proj2 (increment_scope_satisfied (fun _ => False)
                    empty_static_env valuation0 fork)
             (proj1 fork_admits_valuation0)). }
  assert (Hvalue :
    Contract.has_type M empty_static_env valuation0
      (Value_const (Naked_immediate 0)) (constant_type 0)).
  { apply (proj2 (Contract.slice_alias_type_of F M (proj1 slices) k
                    (Const (Naked_immediate 0)) (constant_type 0)
                    empty_static_env valuation0
                    (Value_const (Naked_immediate 0)) eq_refl)).
    split; reflexivity. }
  destruct (Contract.unrestricted_add_equation F M unrestricted base
              (use_of 0) (Name_var x) (constant_type 0) empty_static_env
              valuation0 (Value_const (Naked_immediate 0)) base_fits
              (conj (constant_type_fits 0) I) statics_are_valid Hbase
              eq_refl Hvalue (use_added 0 (or_introl eq_refl)))
    as (valuation & Hextended & Hadmits & _).
  assert (Hx : lookup x valuation = Some (Value_const (Naked_immediate 0))).
  { rewrite (Hextended x); [ reflexivity | vm_compute; reflexivity ]. }
  exists valuation.
  split; [ exact inputs_fit | ]. split; [ exact join_returns | ].
  split; [ exact test_answers_true | ]. split; [ exact folds_report | ].
  split; [ left; reflexivity | ].
  split; [ exact (nothing_brought_in (use_of 0)) | ].
  split; [ exact statics_are_valid | ].
  split; [ exact Hadmits | ]. split; [ | split ].
  - split; [ | exact statics_are_valid ].
    apply (strictly_extended empty_static_env fork valuation0 valuation
             (proj1 (proj1 fork_fits)));
      [ | exact (proj1 fork_admits_valuation0) ].
    intros y Hy. rewrite (fork_knows_x_only y Hy). exact Hx.
  - split.
    + intros y Hy.
      rewrite (use_knows_x_only 0 y (or_introl eq_refl) Hy).
      exists (Value_const (Naked_immediate 0)). exact Hx.
    + intros s w tag fields Hknown Heval Hblock.
      destruct s as [y | sym | c]; cbn in Heval.
      * rewrite (use_knows_x_only 0 y (or_introl eq_refl)
                   (Hknown y eq_refl)) in Heval.
        rewrite Hx in Heval. injection Heval as <-. discriminate Hblock.
      * injection Heval as <-. discriminate Hblock.
      * injection Heval as <-. discriminate Hblock.
  - split.
    + intros y Hy. rewrite (fork_knows_x_only y Hy).
      exists (Value_const (Naked_immediate 0)). exact Hx.
    + intros s w tag fields Hknown Heval Hblock.
      destruct s as [y | sym | c]; cbn in Heval.
      * rewrite (fork_knows_x_only y (Hknown y eq_refl)) in Heval.
        rewrite Hx in Heval. injection Heval as <-. discriminate Hblock.
      * injection Heval as <-. discriminate Hblock.
      * injection Heval as <-. discriminate Hblock.
Qed.

(* So the law gives a valuation that the answer of the join admits and
   in which [x] holds 0, its value at that use. *)
Theorem unrestricted_join_applies :
  exists valuation' : env,
    Contract.admits M empty_static_env valuation' target
    /\ Contract.value_of valuation' (Name_var x)
       = Some (Value_const (Naked_immediate 0)).
Proof.
  destruct premises_of_unrestricted_join_hold
    as (valuation & Hfit & Hcall & Htest & Hreport & Huse & Hbrought & Hvalid
        & Hadmits & Hfork & Hvalued & Hvalued_fork).
  destruct (Contract.unrestricted_join F M unrestricted fork target
              (use_of 0) scope us 0%nat the_analysis report empty_static_env
              valuation Hfit Hcall Htest Hreport Huse Hbrought Hvalid Hadmits
              Hfork Hvalued Hvalued_fork)
    as (valuation' & _ & _ & Htarget & _ & Hdefinitions).
  exists valuation'. split; [ exact Htarget | ].
  apply (Hdefinitions (Name_var x) k
           [(1%nat, Const (Naked_immediate 1));
            (0%nat, Const (Naked_immediate 0))]
           (Const (Naked_immediate 0))).
  - left. reflexivity.
  - right. left. reflexivity.
  - reflexivity.
Qed.

(* The same with no premise on the value of the argument: the laws give
   that the argument has a value, that the answer admits a valuation
   that is valued in it, and that [x] holds that value there. *)
Theorem reported_variable_holds_the_argument :
  exists (valuation' : env) (v : value),
    Contract.admits M empty_static_env valuation' target
    /\ Contract.valued F M empty_static_env valuation' target
    /\ Contract.value_of valuation' (Name_var x) = Some v.
Proof.
  destruct premises_of_unrestricted_join_hold
    as (valuation & Hfit & Hcall & Htest & Hreport & Huse & Hbrought & Hvalid
        & Hadmits & Hfork & Hvalued & Hvalued_fork).
  destruct (Contract.reported_variable_holds_its_argument F M
              (Contract.unrestricted_join F M unrestricted)
              (Contract.slice_created_in_terms_at_uses F M (proj2 slices))
              (Contract.slice_in_terms_stored F M (proj1 slices))
              fork target (use_of 0) scope us 0%nat the_analysis report
              (Name_var x) k
              [(1%nat, Const (Naked_immediate 1));
               (0%nat, Const (Naked_immediate 0))]
              (Const (Naked_immediate 0)) empty_static_env valuation
              Hfit Hcall Htest Hreport Huse Hbrought (or_introl eq_refl)
              (or_intror (or_introl eq_refl)) Hvalid Hadmits Hfork Hvalued
              Hvalued_fork)
    as (valuation' & v & _ & _ & _ & Htarget & Hvalued' & Hx).
  exists valuation', v.
  split; [ exact Htarget | ]. split; [ exact Hvalued' | exact Hx ].
Qed.

End Constants.

(* ======================================================================== *)
(* A variable that the join made                                            *)
(* ======================================================================== *)

(* Two arms of the [Switch] of [Arms] (FlambdaJoinInTermsSpec.v), with
   the identifiers 0 and 1: the parameter [Arms.p] is the block [Arms.y1]
   in the arm of 0 and the block [Arms.y2] in the arm of 1, and
   [Arms.q] is [Arms.z1] and [Arms.z2]. *)
Definition two_blocks_uses : option (list (Typing_env.t * nat)) :=
  match
    Arms.use true 0 (Var Arms.y1) (Var Arms.z1),
    Arms.use true 1 (Var Arms.y2) (Var Arms.z2)
  with
  | Some use0, Some use1 => Some [(use0, 0%nat); (use1, 1%nat)]
  | _, _ => None
  end.

(* What the witness answers on them: the answer of the test of the
   analysis, and what the folds report. *)
Definition two_blocks_answer
    : option
        (option bool
         * option (list (name * flambda_kind * list (nat * simple)))) :=
  match two_blocks_uses with
  | None => None
  | Some us =>
    match
      model_cut_and_n_way_join forgetful_join repaired_choices 20 nat
        Join_env.repaired_choices 5 Arms.fuel Arms.source_env
        (Typing_env.current_scope Arms.source_env) us
    with
    | Some (_, Some a) =>
      Some
        (model_kept_defined_at_uses nat Arms.source_env
           (Typing_env.current_scope Arms.source_env) us a,
         model_created_at_join nat a)
    | Some (_, None) | None => None
    end
  end.

(* The variable that the join makes for the field of the two blocks. *)
Definition made_for_field : variable := 13%positive.

(* The join returns, the test answers [true], and the folds report the
   scrutinee, the two parameters and the variable made for the field,
   which is [Arms.a1] at the use 0 and [Arms.a2] at the use 1. *)
Theorem two_blocks_join_reports :
  two_blocks_answer
  = Some
      (Some true,
       Some
         [(Name_var Arms.s, Naked_number Kind_naked_immediate,
           [(1%nat, Const (Naked_immediate 1));
            (0%nat, Const (Naked_immediate 0))]);
          (Name_var Arms.p, Value,
           [(1%nat, Var Arms.y2); (0%nat, Var Arms.y1)]);
          (Name_var Arms.q, Value,
           [(1%nat, Var Arms.z2); (0%nat, Var Arms.z1)]);
          (Name_var made_for_field, Value,
           [(1%nat, Var Arms.a2); (0%nat, Var Arms.a1)])]).
Proof. vm_compute. reflexivity. Qed.

(* The fork of [Arms] does not know that variable. *)
Theorem made_for_field_is_new :
  Typing_env.mem None Arms.source_env (Name_var made_for_field) = false.
Proof. vm_compute. reflexivity. Qed.

(* ======================================================================== *)
(* The laws of the first class                                              *)
(* ======================================================================== *)

Module First_class.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Lemma class_laws : Contract.first_class_slice F M.
Proof.
  exact (model_has_the_first_class Constants.fuel nat
           Join_env.repaired_choices 5 Constants.join_fuel
           Contract.Width_sixty_four).
Qed.

(* The environment that Simplify makes for a unit that never returns
   (simplify/simplify.ml, lines 73 to 75): [create], then the symbol of
   the module is defined. *)
Definition sym : symbol := 1%positive.

Definition te : Typing_env.t :=
  Typing_env.add_symbol_definition Typing_env.create sym.

(* An argument that is 0 or 1, and a binder that states a tagged
   immediate that is not null. *)
Definition argument_type : flambda_type := these_tagged_immediates [0; 1]%Z.

Definition binder : param_subkind := (false, Subkind_tagged_immediate).

Definition binder_type : flambda_type := unknown_with_subkind Value.

Definition one : value := Value_const (Tagged_immediate 1).

(* The calls return these. *)
Lemma environment_made :
  Contract.create F Typing_env.create
  /\ Contract.add_symbol_definition F Typing_env.create sym te
  /\ Contract.machine_width F te Contract.Width_sixty_four.
Proof. repeat split. Qed.

Lemma types_made :
  Contract.these_tagged_immediates F [0; 1]%Z argument_type
  /\ Contract.unknown_with_subkind F Contract.Width_sixty_four Value binder
       binder_type.
Proof. split; reflexivity. Qed.

Lemma meet_returns :
  exists answer : Contract.or_bottom (flambda_type * Typing_env.t),
    Contract.meet F te argument_type binder_type answer.
Proof. vm_compute. eexists. reflexivity. Qed.

(* The laws of the first class give: the meet is in its domain, since
   the environment and the two types are plain; it answers a type and
   an environment, the environment admits a valuation, and the value 1
   of the argument has the type answered. *)
Theorem argument_keeps_its_value (statics : static_env) :
  statics_valid statics ->
  exists (t' : flambda_type) (te' : Typing_env.t) (valuation' : env),
    Contract.meet F te argument_type binder_type (Contract.Ok (t', te'))
    /\ Contract.admits M statics valuation' te'
    /\ Contract.has_type M statics valuation' one t'.
Proof.
  intros Hvalid.
  pose proof class_laws as Hclass.
  destruct environment_made as (Hcreate & Hsym & Hwidth).
  destruct types_made as (Hargument & Hbinder).
  destruct meet_returns as (answer & Hanswer).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & Hadmits0 & _).
  destruct (Contract.class_add_symbol_definition F M Hclass
              Typing_env.create te sym Hfits0 Hsym)
    as (Hfits & _ & _ & _ & _ & Hadmits).
  assert (Hstart : Contract.admits M statics [] te)
    by exact (Hadmits statics []
                (Hadmits0 statics []
                   (Contract.class_start F M Hclass statics Hvalid I))).
  destruct (Contract.class_more_creators_usable F M Hclass te statics []
              Hfits)
    as (_ & _ & Husable & _).
  assert (Hone : Contract.has_type M statics [] one argument_type).
  { apply (proj2 (Contract.class_these_tagged_immediates F M Hclass
                    [0; 1]%Z argument_type statics [] one Hargument)).
    exists 1%Z. split; [ reflexivity | right; left; reflexivity ]. }
  assert (Hdomain : Contract.meet_in_domain F M te argument_type binder_type).
  { destruct (Contract.class_plain_creators F M Hclass)
      as (_ & _ & _ & Hplain_set & _ & _ & _ & Hplain_binder & _).
    apply (Contract.plain_meet_in_domain F M
             (Contract.class_plain_mild F M Hclass)).
    - exact (proj2 (Contract.class_plain_env_kept F M Hclass)
               Typing_env.create te sym Hsym
               (Contract.class_create_plain F M Hclass I Typing_env.create
                  Hcreate)).
    - exact (Hplain_set [0; 1]%Z argument_type Hargument).
    - apply (Hplain_binder Contract.Width_sixty_four Value binder
               binder_type);
        [ | exact Hbinder ].
      right. right. right. left. reflexivity. }
  destruct (Contract.argument_met_with_binder_type F M
              (Contract.class_machine_width F M Hclass)
              (Contract.class_unknown_with_subkind F M Hclass)
              (Contract.class_more_creators_usable F M Hclass)
              (Contract.class_meet F M Hclass)
              te Contract.Width_sixty_four argument_type binder_type Value
              binder answer statics [] one Hfits Hwidth Hbinder Hdomain
              (Husable [0; 1]%Z argument_type Hargument) Hvalid Hstart Hone
              eq_refl (fun _ => eq_refl) Hanswer)
    as (t' & te' & valuation' & Heq & _ & Hadmitted & Hvalue & _).
  subst answer. exists t', te', valuation'.
  split; [ exact Hanswer | ]. split; [ exact Hadmitted | exact Hvalue ].
Qed.

(* By the law of one kind, with nothing asked of a valuation: where the
   meet answers a type and an environment, the two types are of one
   kind. *)
Theorem met_types_are_of_one_kind (k1 k2 : flambda_kind)
    (t' : flambda_type) (te' : Typing_env.t) :
  Contract.meet F te argument_type binder_type (Contract.Ok (t', te')) ->
  Contract.kind F argument_type k1 ->
  Contract.kind F binder_type k2 ->
  k1 = k2.
Proof.
  intros Hmeet Hk1 Hk2.
  exact (Contract.class_meet_ok_one_kind F M class_laws te te' argument_type
           binder_type t' k1 k2 Hk1 Hk2 Hmeet).
Qed.

(* The witness's type from that binder holds a symbol, which is not a
   tagged immediate: the law of [unknown_with_subkind] goes one way,
   and this witness does not refine the type by what the binder
   states. *)
Theorem binder_type_holds_more (statics : static_env) :
  Contract.has_type M statics [] (Value_symbol sym) binder_type
  /\ value_at statics binder (Value_symbol sym) = false.
Proof.
  split; [ | reflexivity ].
  exact (proj2 (unknown_with_subkind_satisfied statics [] (Value_symbol sym)
                  Value)
           eq_refl).
Qed.

End First_class.

(* ======================================================================== *)
(* The type of one number                                                   *)
(* ======================================================================== *)

Module One_number.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Definition x : variable := 1%positive.

Definition three : value := Value_const (Tagged_immediate 3).

(* A variable is defined, and the equation "is the tagged immediate 3"
   is added on it. *)
Definition te1 : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create x Value
    Name_mode.normal.

Definition number_type : flambda_type := these_tagged_immediates [3%Z].

Definition te2 : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel te1 (Name_var x) number_type
  with
  | Some te => te
  | None => te1
  end.

(* What the witness answers for the variable in a term. *)
Definition answer : flambda_type * simple :=
  match
    Typing_env.type_simple_in_term_exn te2 (Some Name_mode.normal) (Var x)
  with
  | Some (Some r) => r
  | Some None | None => (number_type, Var x)
  end.

Lemma calls_return :
  Contract.create F Typing_env.create
  /\ Contract.add_variable F Typing_env.create x Value te1
  /\ Contract.these_tagged_immediates F [3%Z] number_type
  /\ Contract.kind F number_type Value
  /\ Contract.add_equation F te1 (Name_var x) number_type te2
  /\ Contract.type_simple_in_term F te2 (Var x) (fst answer, snd answer).
Proof.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; vm_compute; reflexivity.
Qed.

(* By the laws of the first class: the environment after the equation
   admits a valuation in which the variable holds 3, the simple answered
   has the value 3 in it, and 3 has the type answered. The equation is
   in its domain: the variable has no type yet. *)
Theorem answer_has_the_value (statics : static_env) :
  statics_valid statics ->
  exists valuation : env,
    Contract.admits M statics valuation te2
    /\ lookup x valuation = Some three
    /\ eval_simple valuation (snd answer) = Some three
    /\ Contract.has_type M statics valuation three (fst answer).
Proof.
  intros Hvalid.
  pose proof First_class.class_laws as Hclass.
  destruct calls_return
    as (Hcreate & Hte1 & Hnumber & Hkind & Hte2 & Hanswer).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & Hadmits0 & Honly).
  assert (Hfresh : ~ Contract.knows M Typing_env.create (Name_var x))
    by (intros Hknown; exact (Honly (Name_var x) Hknown)).
  destruct (Contract.class_add_variable F M Hclass Typing_env.create te1 x
              Value statics [] three Hfits0 Hfresh Hte1)
    as (Hfits1 & Hknows1 & _).
  destruct (Contract.class_more_creators_usable F M Hclass te1 statics
              [(x, three)] Hfits1)
    as (_ & _ & Husable & _).
  assert (Hthree : Contract.has_type M statics [(x, three)] three number_type).
  { apply (proj2 (Contract.class_these_tagged_immediates F M Hclass [3%Z]
                    number_type statics [(x, three)] three Hnumber)).
    exists 3%Z. split; [ reflexivity | left; reflexivity ]. }
  destruct (Contract.let_step_admitted F M (Contract.class_kind F M Hclass)
              (Contract.class_add_variable F M Hclass)
              (Contract.class_add_equation F M Hclass) Typing_env.create te1
              te2 x Value number_type statics [] three Hfits0 Hfresh Hte1
              Hkind (Husable [3%Z] number_type Hnumber) Hvalid
              (Hadmits0 statics []
                 (Contract.class_start F M Hclass statics Hvalid I))
              Hthree Hte2)
    as (valuation & Hextended & Hadmits2 & _).
  assert (Hx : lookup x valuation = Some three).
  { rewrite (Hextended x Hknows1). reflexivity. }
  destruct (Contract.class_type_simple_in_term F M Hclass te2 (Var x)
              (snd answer) (fst answer) statics valuation Hadmits2 Hanswer)
    as (Hsame & Htype).
  exists valuation. split; [ exact Hadmits2 | ]. split; [ exact Hx | ].
  split; [ rewrite Hsame; exact Hx | exact (Htype three Hx) ].
Qed.

(* By the laws of the first class: after the two calls, the variable is
   the only one that may occur in terms. *)
Theorem in_terms_after_the_let (y : variable) :
  Contract.in_terms M te2 y <-> y = x.
Proof.
  pose proof First_class.class_laws as Hclass.
  destruct calls_return as (Hcreate & Hte1 & Hnumber & Hkind & Hte2 & _).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & _ & Honly).
  assert (Hfresh : ~ Contract.knows M Typing_env.create (Name_var x))
    by (intros Hknown; exact (Honly (Name_var x) Hknown)).
  destruct (Contract.class_add_variable F M Hclass Typing_env.create te1 x
              Value empty_static_env [] three Hfits0 Hfresh Hte1)
    as (Hfits1 & _).
  destruct (Contract.class_more_creators_usable F M Hclass te1
              empty_static_env [] Hfits1)
    as (_ & _ & Husable & _).
  destruct (Contract.let_step_in_terms F M
              (Contract.class_add_variable F M Hclass)
              (Contract.class_add_variable_in_terms F M Hclass)
              (Contract.class_add_equation_in_terms F M Hclass)
              Typing_env.create te1 te2 x y Value number_type Hfits0 Hfresh
              Hte1 (proj1 (Husable [3%Z] number_type Hnumber)) Hkind Hte2)
    as [Hto Hfrom].
  split.
  - intros Hy. destruct (Hto Hy) as [Heq | Hbefore]; [ exact Heq | ].
    exfalso.
    exact (Contract.class_create_in_terms F M Hclass Typing_env.create y
             Hcreate Hbefore).
  - intros Heq. exact (Hfrom (or_introl Heq)).
Qed.

(* The witness answers nothing for a variable that may not occur in
   terms: one that is out of scope (in the environment of the body of a
   function), and one that exists only in types. *)
Theorem no_answer_out_of_terms :
  Typing_env.type_simple_in_term_exn (Typing_env.closure_env te1)
    (Some Name_mode.normal) (Var x)
  = Some None
  /\ Typing_env.type_simple_in_term_exn
       (Typing_env.add_variable_definition Typing_env.create x Value
          Name_mode.in_types)
       (Some Name_mode.normal) (Var x)
     = Some None.
Proof. split; vm_compute; reflexivity. Qed.

(* The form that this witness has, which a user does not go by: the
   simple answered is the constant. *)
Theorem witness_answers_the_constant :
  snd answer = Const (Tagged_immediate 3).
Proof. vm_compute. reflexivity. Qed.

(* By the laws of the first class, with no premise on what is plain:
   the variable is the only name that the environment has after the
   equation. The type of the one number is plain, so that environment
   is plain too. *)
Theorem only_the_variable_is_known (n : name) :
  (Contract.knows M te2 n <-> n = Name_var x)
  /\ Contract.plain_env M te2.
Proof.
  pose proof First_class.class_laws as Hclass.
  destruct calls_return as (Hcreate & Hte1 & _ & Hkind & Hte2 & _).
  assert (Hnumber : Contract.this_tagged_immediate F 3%Z number_type)
    by reflexivity.
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & _ & Honly).
  assert (Hfresh : forall n' : name, ~ Contract.knows M Typing_env.create n')
    by (intros n' Hknown; exact (Honly n' Hknown)).
  pose proof (proj1 (Contract.class_add_variable F M Hclass Typing_env.create
                       te1 x Value empty_static_env [] three Hfits0
                       (Hfresh (Name_var x)) Hte1))
    as Hfits1.
  destruct (Contract.class_creators_usable F M Hclass te1 empty_static_env []
              Hfits1)
    as (_ & _ & Husable & _).
  pose proof (proj1 (Husable 3%Z number_type Hnumber)) as Htype.
  destruct (Contract.class_plain_creators F M Hclass) as (_ & Hplain & _).
  split.
  - destruct (Contract.variable_defined_with_a_type F M
                (Contract.class_add_variable F M Hclass)
                (Contract.class_add_equation_keeps F M Hclass)
                (Contract.class_new_variable_equation F M Hclass)
                Typing_env.create te1 te2 x Value number_type Hfits0
                (Hfresh (Name_var x)) Hte1 Htype Hkind Hte2)
      as (_ & Hknown & _).
    split.
    + intros Hn. destruct (proj1 (Hknown n) Hn) as [Heq | Hbefore];
        [ exact Heq | exfalso; exact (Hfresh n Hbefore) ].
    + intros Heq. exact (proj2 (Hknown n) (or_introl Heq)).
  - exact (Contract.variable_defined_keeps_plain F M
             (Contract.class_add_variable F M Hclass)
             (Contract.class_plain_mild F M Hclass)
             (Contract.class_plain_env_kept F M Hclass)
             (Contract.class_add_equation_plain F M Hclass)
             Typing_env.create te1 te2 x Value number_type Hfits0
             (Contract.class_create_plain F M Hclass I Typing_env.create
                Hcreate)
             (Hfresh (Name_var x)) Hte1 Htype
             (Hplain 3%Z number_type Hnumber) Hkind Hte2).
Qed.

End One_number.

(* ======================================================================== *)
(* A continuation with one use                                              *)
(* ======================================================================== *)

Module One_use.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Lemma laws : Contract.second_class_slice F M.
Proof.
  exact (model_has_the_second_class Constants.fuel nat
           Join_env.repaired_choices 5 Constants.join_fuel
           Contract.Width_sixty_four).
Qed.

Definition y : variable := 1%positive.
Definition p : variable := 2%positive.
Definition five : value := Value_const (Tagged_immediate 5).
Definition id : nat := 7.

(* The environment before the continuation; the fork, where the
   parameter [p] is defined; and the use, which is two scopes further:
   the body binds [y], and the use passes [y] for [p]. *)
Definition base : Typing_env.t := Typing_env.increment_scope Typing_env.create.

Definition fork : Typing_env.t :=
  Typing_env.add_variable_definition base p Value Name_mode.normal.

Definition scoped : Typing_env.t := Typing_env.increment_scope base.

Definition body : Typing_env.t :=
  Typing_env.add_variable_definition scoped y Value Name_mode.normal.

Definition argument_type : flambda_type := alias_type_of Value (Var y).

Definition use0 : Typing_env.t :=
  Typing_env.add_variable_definition body p Value Name_mode.normal.

Definition use : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel use0 (Name_var p) argument_type
  with
  | Some te => te
  | None => use0
  end.

Definition scope : Scope.t := Typing_env.current_scope base.

Definition answer : option (Typing_env.t * option (Analysis.t nat)) :=
  model_cut_and_n_way_join forgetful_join repaired_choices Constants.fuel nat
    Join_env.repaired_choices 5 Constants.join_fuel fork scope [(use, id)].

Definition handler : Typing_env.t :=
  match answer with
  | Some (te', _) => te'
  | None => fork
  end.

Definition the_analysis : Analysis.t nat :=
  match answer with
  | Some (_, Some a) => a
  | Some (_, None) | None => Analysis.empty
  end.

(* The calls return. The type answered for [y] in the body is the alias
   type of [y]; the test of the analysis answers [true]; the folds
   report no variable; and [p] is its own canonical simple under the
   handler's environment. *)
Lemma calls_return :
  Contract.create F Typing_env.create
  /\ Contract.increment_scope F Typing_env.create base
  /\ Contract.add_variable F base p Value fork
  /\ Contract.increment_scope F base scoped
  /\ Contract.add_variable F scoped y Value body
  /\ Contract.type_simple_in_term F body (Var y) (argument_type, Var y)
  /\ Contract.add_variable F body p Value use0
  /\ Contract.add_equation F use0 (Name_var p) argument_type use
  /\ Contract.current_scope F base scope
  /\ Contract.cut_and_n_way_join F fork scope [(use, id)]
       (handler, Some the_analysis)
  /\ Contract.kept_defined_at_uses F fork scope [(use, id)] the_analysis true
  /\ Contract.created_at_join F the_analysis []
  /\ Contract.get_canonical_simple F handler (Var p) (Some (Var p)).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The join brings [y] into the handler's environment under its own
   name, as a variable that may not occur in terms, and the canonical
   simple of [y] there, at the normal name mode, is the parameter. *)
Theorem the_argument_is_brought_in :
  Contract.knows M handler (Name_var y)
  /\ ~ Contract.in_terms M handler y
  /\ Contract.get_canonical_simple F handler (Var y) (Some (Var p)).
Proof.
  split; [ vm_compute; reflexivity | ].
  split; [ | vm_compute; reflexivity ].
  intros Hy. vm_compute in Hy. discriminate Hy.
Qed.

(* By the law of one use, whatever the folds report is nothing: no
   extra parameter is to be made. *)
Theorem nothing_is_reported
    (created : list (name * flambda_kind * list (nat * simple))) :
  Contract.created_at_join F the_analysis created -> created = [].
Proof.
  destruct calls_return
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hjoin & _).
  exact (Contract.second_one_use_reports_nothing F M laws fork handler use
           scope id the_analysis created Hjoin).
Qed.

(* By the laws of what is plain: the fork and the use are plain. The
   first environment is plain, a new scope and a new variable keep an
   environment plain, and so does an equation of a plain type; the type
   of the argument is an alias type, which is plain. *)
Lemma environments_are_plain :
  Contract.plain_env M fork /\ Contract.plain_env M use.
Proof.
  pose proof laws as Hlaws.
  pose proof (Contract.second_first_class F M Hlaws) as Hclass.
  destruct calls_return
    as (Hcreate & Hbase & Hfork & Hscoped & Hbody & Hterm & Huse0 & Huse & _).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & _ & Honly).
  destruct (Contract.class_plain_env_kept F M Hclass) as (Hkept & _).
  destruct (Contract.second_increment_scope F M Hlaws Typing_env.create base
              Hfits0 Hbase)
    as (Hfits_base & Hnames_base & _ & _ & _ & _ & _ & _ & Hplain_base
        & _).
  destruct (Contract.second_increment_scope F M Hlaws base scoped Hfits_base
              Hscoped)
    as (Hfits_scoped & Hnames_scoped & _ & _ & _ & _ & _ & _
        & Hplain_scoped & _).
  assert (Hnone : forall x : variable, ~ Contract.knows M base (Name_var x)).
  { intros x Hx. exact (Honly _ (proj1 (Hnames_base _) Hx)). }
  assert (Hfresh_y : ~ Contract.knows M scoped (Name_var y)).
  { intros Hy. exact (Hnone y (proj1 (Hnames_scoped _) Hy)). }
  destruct (Contract.class_add_variable F M Hclass scoped body y Value
              empty_static_env [] five Hfits_scoped Hfresh_y Hbody)
    as (Hfits_body & Hknows_y & Hkind_y & _).
  assert (Hfresh_p : ~ Contract.knows M body (Name_var p)).
  { intros Hp.
    destruct (proj1 (Contract.second_add_variable_names F M Hlaws scoped
                       body y Value Hbody) _ Hp) as [Heq | Hbefore].
    - discriminate Heq.
    - exact (Hnone p (proj1 (Hnames_scoped _) Hbefore)). }
  destruct (Contract.class_add_variable F M Hclass body use0 p Value
              empty_static_env [] five Hfits_body Hfresh_p Huse0)
    as (Hfits_use0 & _ & _ & Hnames_use0 & Hkinds_use0 & _).
  assert (Hplain_at_base : Contract.plain_env M base)
    by exact (proj2 Hplain_base
                (Contract.class_create_plain F M Hclass I Typing_env.create
                   Hcreate)).
  assert (Hplain_body : Contract.plain_env M body)
    by exact (Hkept scoped body y Value Hbody
                (proj2 Hplain_scoped Hplain_at_base)).
  split; [ exact (Hkept base fork p Value Hfork Hplain_at_base) | ].
  apply (Contract.variable_defined_keeps_plain F M
           (Contract.class_add_variable F M Hclass)
           (Contract.class_plain_mild F M Hclass)
           (Contract.class_plain_env_kept F M Hclass)
           (Contract.class_add_equation_plain F M Hclass) body use0 use p
           Value argument_type Hfits_body Hplain_body Hfresh_p Huse0);
    [ | | reflexivity | exact Huse ].
  - destruct (Contract.class_creators_usable F M Hclass use0
                empty_static_env [] Hfits_use0)
      as (_ & _ & _ & Halias).
    exact (proj1 (Halias Value (Var y) argument_type eq_refl
                    (conj (Hnames_use0 _ Hknows_y)
                       (Hkinds_use0 _ _ Hkind_y)))).
  - exact (Contract.term_type_is_plain F M
             (Contract.second_type_simple_in_term_alias F M Hlaws)
             (Contract.class_plain_creators F M Hclass) body (Var y) (Var y)
             argument_type Hfits_body Hterm).
Qed.

(* By the laws of the second class, under the empty static
   environment: the inputs of the join fit, the use comes from the
   fork, and the handler's environment admits a valuation, valued in
   it, in which the parameter holds the value that the argument has at
   the use. *)
Theorem handler_admits_the_argument :
  Contract.join_inputs_fit F M fork scope [(use, id)]
  /\ Contract.use_of_fork F M fork use
  /\ exists valuation : env,
       Contract.admits M empty_static_env valuation handler
       /\ Contract.valued F M empty_static_env valuation handler
       /\ lookup p valuation = Some five.
Proof.
  pose proof Constants.statics_are_valid as Hvalid.
  set (statics := empty_static_env) in *.
  pose proof laws as Hlaws.
  pose proof (Contract.second_first_class F M Hlaws) as Hclass.
  destruct calls_return
    as (Hcreate & Hbase & Hfork & Hscoped & Hbody & Hterm & Huse0 & Huse & _
        & Hjoin & _ & Hreport & _).
  (* The environments. *)
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & Hadmits0 & Honly).
  pose proof (Contract.second_increment_scope F M Hlaws Typing_env.create
                base Hfits0 Hbase) as Hunchanged_base.
  destruct Hunchanged_base as (Hfits_base & Hnames_base & _ & _ & _
                               & Hadmits_base & _).
  assert (Hnone : forall x : variable, ~ Contract.knows M base (Name_var x)).
  { intros x Hx. exact (Honly _ (proj1 (Hnames_base _) Hx)). }
  pose proof (Contract.second_increment_scope F M Hlaws base scoped
                Hfits_base Hscoped) as Hunchanged_scoped.
  destruct Hunchanged_scoped
    as (Hfits_scoped & Hnames_scoped & _ & _ & _ & Hadmits_scoped & _).
  assert (Hfresh_y : ~ Contract.knows M scoped (Name_var y)).
  { intros Hy. exact (Hnone y (proj1 (Hnames_scoped _) Hy)). }
  destruct (Contract.class_add_variable F M Hclass scoped body y Value
              statics [] five Hfits_scoped Hfresh_y Hbody)
    as (Hfits_body & Hknows_y & _ & _ & _ & Hadmits_body).
  assert (Hfresh_p : ~ Contract.knows M body (Name_var p)).
  { intros Hp.
    destruct (proj1 (Contract.second_add_variable_names F M Hlaws scoped
                       body y Value Hbody) _ Hp) as [Heq | Hbefore].
    - discriminate Heq.
    - exact (Hnone p (proj1 (Hnames_scoped _) Hbefore)). }
  destruct (Contract.class_add_variable F M Hclass body use0 p Value statics
              [(y, five)] five Hfits_body Hfresh_p Huse0)
    as (Hfits_use0 & Hknows_p & Hkind_p & Hnames_use0 & Hkinds_use0
        & Hadmits_use0).
  (* The admitted valuations. *)
  assert (Hstart : Contract.admits M statics [] Typing_env.create)
    by exact (Hadmits0 statics []
                (Contract.class_start F M Hclass statics Hvalid I)).
  assert (Hadm_base : Contract.admits M statics [] base)
    by exact (proj2 (Hadmits_base statics []) Hstart).
  assert (Hadm_body : Contract.admits M statics [(y, five)] body)
    by exact (Hadmits_body (proj2 (Hadmits_scoped statics []) Hadm_base)
                eq_refl).
  assert (Hadm_use0 : Contract.admits M statics [(p, five); (y, five)] use0)
    by exact (Hadmits_use0 Hadm_body eq_refl).
  (* The valuations are valued: from the start, by the laws. *)
  assert (Hfive : Contract.in_range statics five).
  { intros tag fields Hblock. discriminate Hblock. }
  assert (Hvalued0 : Contract.valued F M statics [] Typing_env.create).
  { apply (Contract.valued_at_the_start F M
             (Contract.second_create_no_variable F M Hlaws));
      [ | exact Hcreate ].
    intros sym tag fields Hblock. discriminate Hblock. }
  assert (Hvalued_base : Contract.valued F M statics [] base)
    by exact (Contract.valued_unchanged F M Typing_env.create base statics
                []
                (Contract.second_increment_scope F M Hlaws Typing_env.create
                   base Hfits0 Hbase)
                Hvalued0).
  assert (Hvalued_use0 :
    Contract.valued F M statics [(p, five); (y, five)] use0).
  { apply (Contract.valued_after_add_variable F M
             (Contract.second_add_variable_stores F M Hlaws) body use0 p
             Value statics [(y, five)] five Huse0 Hfive).
    apply (Contract.valued_after_add_variable F M
             (Contract.second_add_variable_stores F M Hlaws) scoped body y
             Value statics [] five Hbody Hfive).
    exact (Contract.valued_unchanged F M base scoped statics []
             (Contract.second_increment_scope F M Hlaws base scoped
                Hfits_base Hscoped)
             Hvalued_base). }
  (* The type of the argument, found in the body, is given in the
     environment where the parameter is defined. *)
  destruct (Contract.term_type_in_later_environment F M
              (Contract.class_alias_type_of F M Hclass)
              (Contract.class_creators_usable F M Hclass)
              (Contract.class_type_simple_in_term F M Hclass)
              (Contract.second_type_simple_in_term_alias F M Hlaws) body
              use0 (Var y) (Var y) argument_type statics [(y, five)]
              [(p, five); (y, five)] five Hfits_body Hadm_body Hterm eq_refl
              Hfits_use0 Hnames_use0 Hkinds_use0 eq_refl)
    as (Hfive_type & Husable).
  assert (Hkind_argument : Contract.kind F argument_type Value)
    by reflexivity.
  assert (Huntyped : Contract.untyped F M use0 p Value)
    by exact (Contract.Untyped_defined F M body use0 p Value Hfits_body
                Hfresh_p Huse0).
  destruct (Contract.add_equation_of_admitted F M
              (Contract.class_admits_valid_statics F M Hclass)
              (Contract.class_add_equation F M Hclass) use0 use (Name_var p)
              argument_type statics [(p, five); (y, five)] five Hfits_use0
              (or_introl
                 (ex_intro _ p
                    (ex_intro _ Value
                       (conj eq_refl (conj Huntyped Hkind_argument)))))
              Husable Hadm_use0 eq_refl Hfive_type Huse)
    as (valuation & Hextended & Hadm_use & Hvalued_kept).
  pose proof (Hvalued_kept Hvalued_use0) as Hvalued_use.
  destruct (Contract.class_add_equation_keeps F M Hclass use0 use
              (Name_var p) argument_type Value Hfits_use0 (proj1 Husable)
              Hkind_argument Hkind_p Huse)
    as (_ & Hnames_use & Hkinds_use).
  (* The use is made from the environment before the continuation. *)
  assert (Hmade : Contract.made_from F M base use).
  { apply (Contract.Made_equation F M base use0 use (Name_var p)
             argument_type Value);
      [ | exact (proj1 Husable) | exact Hkind_argument | exact Hkind_p
        | exact Huse ].
    apply (Contract.Made_variable F M base body use0 p Value);
      [ | exact Hfresh_p | exact Huse0 ].
    apply (Contract.Made_variable F M base scoped body y Value);
      [ | exact Hfresh_y | exact Hbody ].
    apply (Contract.Made_unchanged F M base base scoped);
      [ apply Contract.Made_base | ].
    exact (Contract.second_increment_scope F M Hlaws base scoped Hfits_base
             Hscoped). }
  destruct (Contract.made_from_keeps F M
              (Contract.class_add_variable F M Hclass)
              (Contract.second_add_variable_names F M Hlaws)
              (Contract.class_add_equation_keeps F M Hclass)
              (Contract.second_add_equation_symbols F M Hlaws)
              (Contract.class_meet_keeps F M Hclass)
              (Contract.second_meet_names F M Hlaws)
              (Contract.second_add_env_extension_keeps F M Hlaws)
              (Contract.second_join_keeps F M Hlaws)
              (Contract.second_join_names F M Hlaws) base use Hfits_base
              Hmade)
    as (Hfits_use & _ & Hkinds_base_use & Hsymbols_use).
  assert (Hadded : Contract.variables_added F base [(p, Value)] fork).
  { exists fork. split; [ exact Hfork | reflexivity ]. }
  destruct (Contract.joinable_where_made F M
              (Contract.class_add_variable F M Hclass)
              (Contract.second_add_variable_names F M Hlaws)
              (Contract.second_joinable F M Hlaws) base fork use scope
              [(p, Value)] Hfits_base)
    as (Hfits_fork & Hjoinable);
    [ repeat constructor; intros []
    | intros param _; apply Hnone
    | exact Hadded
    | exact Hfits_use
    | exact Hkinds_base_use
    | exact Hsymbols_use
    | intros param [<- | []]; exact (Hkinds_use _ _ Hkind_p)
    | ].
  assert (Hfit : Contract.join_inputs_fit F M fork scope [(use, id)]).
  { split; [ exact Hfits_fork | ].
    split; [ repeat constructor; intros [] | ].
    intros use' id' [Heq | []]. injection Heq as <- <-.
    split; [ exact Hfits_use | exact Hjoinable ]. }
  assert (Hof : Contract.use_of_fork F M fork use).
  { exists base, [(p, Value)].
    exact (conj Hfits_base (conj Hadded Hmade)). }
  split; [ exact Hfit | ]. split; [ exact Hof | ].
  (* The fork admits the valuation at the use, which is valued in it. *)
  assert (Hp : lookup p valuation = Some five).
  { rewrite (Hextended p Hknows_p). reflexivity. }
  assert (Hextended_fork : Contract.extended M fork [(p, five)] valuation).
  { intros x Hx.
    destruct (proj1 (Contract.second_add_variable_names F M Hlaws base fork
                       p Value Hfork) _ Hx) as [Heq | Hbefore].
    - injection Heq as ->. exact Hp.
    - exfalso. exact (Hnone x Hbefore). }
  destruct (Contract.class_add_variable F M Hclass base fork p Value statics
              [] five Hfits_base (Hnone p) Hfork)
    as (_ & _ & _ & _ & _ & Hadmits_fork).
  assert (Hadm_fork : Contract.admits M statics valuation fork)
    by exact (Contract.second_admits_extended F M Hlaws fork statics
                [(p, five)] valuation Hfits_fork
                (Hadmits_fork Hadm_base eq_refl) Hextended_fork).
  assert (Hvalued_fork : Contract.valued F M statics valuation fork).
  { apply (Contract.valued_extended F M
             (Contract.second_stored_known F M Hlaws) fork statics
             [(p, five)] valuation Hextended_fork).
    exact (Contract.valued_after_add_variable F M
             (Contract.second_add_variable_stores F M Hlaws) base fork p
             Value statics [] five Hfork Hfive Hvalued_base). }
  destruct environments_are_plain as (Hplain_fork & Hplain_use).
  destruct (Contract.join_of_one_use F M (Contract.second_join F M Hlaws)
              (Contract.second_kept_defined_at_one_use F M Hlaws) fork
              handler use scope id the_analysis [] statics valuation Hfit
              Hplain_fork Hplain_use Hof Hjoin Hreport Hvalid Hadm_use
              Hadm_fork Hvalued_use Hvalued_fork)
    as (valuation' & _ & Hextended_handler & Hadm_handler & Hvalued_handler
        & _).
  exists valuation'. split; [ exact Hadm_handler | ].
  split; [ exact Hvalued_handler | ].
  rewrite (Hextended_handler p ltac:(vm_compute; reflexivity)). exact Hp.
Qed.

(* By the two laws of a join of one use in its domain: the handler's
   environment is plain, and it has no variable but those of the fork
   and of the use. *)
Theorem handler_is_plain :
  Contract.plain_env M handler
  /\ forall x : variable,
       Contract.knows M handler (Name_var x) ->
       Contract.knows M fork (Name_var x)
       \/ Contract.knows M use (Name_var x).
Proof.
  pose proof laws as Hlaws.
  destruct calls_return
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hjoin & _).
  destruct handler_admits_the_argument as (Hfit & Hof & _).
  destruct environments_are_plain as (Hplain_fork & Hplain_use).
  assert (Hdomain : Contract.join_in_domain F M fork [(use, id)]).
  { split; [ exact Hplain_fork | ].
    exists use, id.
    split; [ reflexivity | exact (conj Hplain_use Hof) ]. }
  split.
  - exact (Contract.second_join_one_use_plain F M Hlaws fork handler use
             scope id the_analysis Hfit Hdomain Hjoin).
  - exact (proj1 (Contract.second_join_one_use_variables F M Hlaws fork
                    handler use scope id the_analysis Hfit Hdomain Hjoin)).
Qed.

(* What Simplify does to the handler's environment before it goes into
   the handler: the extension with no equation is added, the code age
   relation of the environment before the continuation is set, and the
   scope of the level is raised. *)
Definition entered : Typing_env.t :=
  Typing_env.bump_current_level_scope
    (Typing_env.with_code_age_relation handler
       (Typing_env.code_age_relation base)).

Lemma calls_after_the_join_return :
  Contract.add_env_extension F handler [] handler
  /\ Contract.code_age_relation F base (Typing_env.code_age_relation base)
  /\ Contract.with_code_age_relation F handler
       (Typing_env.code_age_relation base)
       (Typing_env.with_code_age_relation handler
          (Typing_env.code_age_relation base))
  /\ Contract.bump_current_level_scope F
       (Typing_env.with_code_age_relation handler
          (Typing_env.code_age_relation base))
       entered.
Proof.
  split; [ vm_compute; reflexivity | ]. repeat split.
Qed.

(* By the laws: the three calls keep what the handler's environment
   admits, and what is valued in it. *)
Theorem entered_as_the_handler (valuation : env) :
  Contract.admits M empty_static_env valuation handler ->
  Contract.valued F M empty_static_env valuation handler ->
  Contract.admits M empty_static_env valuation entered
  /\ Contract.valued F M empty_static_env valuation entered.
Proof.
  intros Hadmits Hvalued.
  pose proof laws as Hlaws.
  destruct calls_return
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hjoin & _ & Hreport & _).
  destruct calls_after_the_join_return as (Hempty & _ & Hages & Hbump).
  destruct (Contract.second_join_keeps F M Hlaws fork handler scope
              [(use, id)] the_analysis [] (proj1 handler_admits_the_argument)
              Hjoin Hreport) as (Hfits & _).
  pose proof (Contract.second_add_env_extension_empty F M Hlaws handler
                handler Hfits Hempty) as Hsame1.
  pose proof (Contract.second_with_code_age_relation F M Hlaws handler _ _
                (proj1 Hsame1) Hages) as Hsame2.
  pose proof (Contract.second_bump_current_level_scope F M Hlaws _ entered
                (proj1 Hsame2) Hbump) as Hsame3.
  split.
  - destruct Hsame2 as (_ & _ & _ & _ & _ & Hadmits2 & _).
    destruct Hsame3 as (_ & _ & _ & _ & _ & Hadmits3 & _).
    exact (proj2 (Hadmits3 _ _) (proj2 (Hadmits2 _ _) Hadmits)).
  - exact (Contract.valued_unchanged F M _ entered _ _ Hsame3
             (Contract.valued_unchanged F M handler _ _ _ Hsame2 Hvalued)).
Qed.

End One_use.

(* ======================================================================== *)
(* Two uses, of which one lacks a variable that the join brings in          *)
(* ======================================================================== *)

(* The instance of the model (FlambdaJoinRepairSpec.v, [Brought_in];
   FlambdaJoinBroughtInEmptySpec.v). The fork has [p] and [g]. The first
   use defines [x] and makes [p] a block whose field is [x]; the second
   use makes [p] one of two tagged immediates and has no [x]. *)
Module One_use_lacks.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Definition fork : Typing_env.t := Brought_in.initial_tenv.
Definition scope : Scope.t := Typing_env.current_scope fork.

Definition first_use : Typing_env.t :=
  Brought_in_empty.first_with Brought_in.type_of_x.

Definition second_use : Typing_env.t := Brought_in.second_env.

Definition us : list (Typing_env.t * nat) :=
  [(second_use, 1%nat); (first_use, 0%nat)].

Definition answer : option (Typing_env.t * option (Analysis.t nat)) :=
  model_cut_and_n_way_join forgetful_join repaired_choices Constants.fuel nat
    Join_env.repaired_choices 5 Constants.join_fuel fork scope us.

Definition target : Typing_env.t :=
  match answer with
  | Some (te', _) => te'
  | None => fork
  end.

Definition the_analysis : Analysis.t nat :=
  match answer with
  | Some (_, Some a) => a
  | Some (_, None) | None => Analysis.empty
  end.

(* The witness's join answers. Its answer stores [x], which the first
   use stores and the fork and the second use do not: the join brought
   [x] in from the first use. So the second use does not have the
   premise [brought_in_known] of [law_join_unrestricted], and the law
   does not apply to a valuation at the second use. *)
Theorem the_second_use_lacks_a_variable :
  Contract.cut_and_n_way_join F fork scope us (target, Some the_analysis)
  /\ Contract.stores M target Brought_in.x
  /\ Contract.stores M first_use Brought_in.x
  /\ ~ Contract.stores M fork Brought_in.x
  /\ ~ Contract.stores M second_use Brought_in.x
  /\ ~ Contract.brought_in_known F M fork target second_use us.
Proof.
  assert (Hfork : ~ Contract.stores M fork Brought_in.x).
  { intros Hx. vm_compute in Hx. discriminate Hx. }
  assert (Hsecond : ~ Contract.stores M second_use Brought_in.x).
  { intros Hx. vm_compute in Hx. discriminate Hx. }
  assert (Htarget : Contract.stores M target Brought_in.x)
    by (vm_compute; reflexivity).
  assert (Hfirst : Contract.stores M first_use Brought_in.x)
    by (vm_compute; reflexivity).
  split; [ vm_compute; reflexivity | ].
  split; [ exact Htarget | ]. split; [ exact Hfirst | ].
  split; [ exact Hfork | ]. split; [ exact Hsecond | ].
  intros Hbrought. apply Hsecond.
  apply (Hbrought Brought_in.x Htarget Hfork).
  exists first_use, 0%nat. split; [ right; left; reflexivity | exact Hfirst ].
Qed.

End One_use_lacks.

(* ======================================================================== *)
(* A parameter that is given the type of its argument                       *)
(* ======================================================================== *)

(* What Simplify does for a parameter whose binder states a subkind
   (simplify/join_points.ml, lines 286 to 301), on the witness. The use
   has the variable [a], a value. The parameter [p] is defined; the
   type that its binder gives is met with the recorded type of the
   argument, which is the alias type of [a]; the type answered is given
   to [p]; then a variable [q] is defined. *)
Module Alias.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Lemma class_laws : Contract.second_class_slice F M.
Proof.
  exact (model_has_the_second_class Constants.fuel nat
           Join_env.repaired_choices 5 Constants.join_fuel
           Contract.Width_sixty_four).
Qed.

Definition a : variable := 1%positive.
Definition p : variable := 2%positive.
Definition q : variable := 3%positive.

Definition use : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create a Value
    Name_mode.normal.

Definition defined : Typing_env.t :=
  Typing_env.add_variable_definition use p Value Name_mode.normal.

Definition binder : param_subkind := (false, Subkind_tagged_immediate).
Definition binder_type : flambda_type := unknown_with_subkind Value.
Definition recorded : flambda_type := alias_type_of Value (Var a).

Definition met : option (Or_bottom.t (flambda_type * Typing_env.t)) :=
  Meet.meet forgetful_join repaired_choices Constants.fuel defined
    binder_type recorded.

Definition met_type : flambda_type :=
  match met with
  | Some (Or_bottom.Ok (t, _)) => t
  | Some Or_bottom.Bottom | None => recorded
  end.

Definition met_env : Typing_env.t :=
  match met with
  | Some (Or_bottom.Ok (_, te)) => te
  | Some Or_bottom.Bottom | None => defined
  end.

Definition handler : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel met_env (Name_var p) met_type
  with
  | Some te => te
  | None => met_env
  end.

Definition later : Typing_env.t :=
  Typing_env.add_variable_definition handler q Value Name_mode.normal.

(* The calls return these. *)
Lemma calls_return :
  Contract.create F Typing_env.create
  /\ Contract.add_variable F Typing_env.create a Value use
  /\ Contract.add_variable F use p Value defined
  /\ Contract.unknown_with_subkind F Contract.Width_sixty_four Value binder
       binder_type
  /\ Contract.alias_type_of F Value (Var a) recorded
  /\ Contract.meet F defined binder_type recorded
       (Contract.Ok (met_type, met_env))
  /\ Contract.add_equation F met_env (Name_var p) met_type handler
  /\ Contract.add_variable F handler q Value later.
Proof. vm_compute. repeat split. Qed.

(* The last environment is not bottom, and the type that the meet
   answers is the recorded type. *)
Lemma not_bottom : Typing_env.is_bottom later = false /\ met_type = recorded.
Proof. split; vm_compute; reflexivity. Qed.

(* What the laws ask of the calls, from the laws: the environments
   have the invariant, the types may be given, and the environment with
   the parameter defined is plain. *)
Lemma the_premises :
  Contract.fits M defined
  /\ Contract.plain_env M defined
  /\ Contract.type_fits M defined binder_type
  /\ Contract.type_fits M defined recorded
  /\ Contract.fits M met_env
  /\ Contract.type_fits M met_env met_type
  /\ Contract.kind_in M met_env (Name_var p) Value
  /\ Contract.fits M handler.
Proof.
  pose proof (Contract.second_first_class F M class_laws) as Hfirst.
  destruct calls_return
    as (Hcreate & Huse & Hdefined & Hbinder & Hrecorded & Hmeet & Hequation
        & _).
  destruct (Contract.class_create F M Hfirst Typing_env.create Hcreate)
    as (Hfits0 & _).
  assert (Hfresh_a : ~ Contract.knows M Typing_env.create (Name_var a))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (Contract.class_add_variable F M Hfirst Typing_env.create use a
              Value empty_static_env [] (Value_const (Tagged_immediate 0))
              Hfits0 Hfresh_a Huse)
    as (Hfits_use & Ha & Ha_kind & _).
  assert (Hfresh_p : ~ Contract.knows M use (Name_var p))
    by (intros Hknown; vm_compute in Hknown; discriminate Hknown).
  destruct (Contract.class_add_variable F M Hfirst use defined p Value
              empty_static_env [] (Value_const (Tagged_immediate 0))
              Hfits_use Hfresh_p Hdefined)
    as (Hfits & Hp & Hp_kind & Hnames & Hkinds & _).
  destruct (Contract.class_plain_env_kept F M Hfirst) as (Hplain_kept & _).
  pose proof (Hplain_kept use defined p Value Hdefined
                (Hplain_kept Typing_env.create use a Value Huse
                   (Contract.class_create_plain F M Hfirst I Typing_env.create
                      Hcreate)))
    as Hplain.
  assert (Ha_at : Contract.simple_at_kind M defined (Var a) Value)
    by exact (conj (Hnames _ Ha) (Hkinds _ _ Ha_kind)).
  destruct (Contract.class_creators_usable F M Hfirst defined
              empty_static_env [] Hfits)
    as (_ & _ & _ & Halias_usable).
  destruct (Contract.class_more_creators_usable F M Hfirst defined
              empty_static_env [] Hfits)
    as (Hbinder_usable & _).
  pose proof (proj1 (Halias_usable Value (Var a) recorded Hrecorded Ha_at))
    as Hrecorded_fits.
  pose proof (proj1 (Hbinder_usable Value binder binder_type Hbinder))
    as Hbinder_fits.
  destruct (Contract.class_meet_keeps F M Hfirst defined met_env binder_type
              recorded met_type Value Hfits Hbinder_fits Hrecorded_fits
              eq_refl eq_refl Hmeet)
    as (Hfits_met & Hmet_type_fits & Hmet_kind & _).
  assert (Hp_met : Contract.kind_in M met_env (Name_var p) Value).
  { exact (proj1 (Contract.second_meet_names F M class_laws defined met_env
                    binder_type recorded met_type Hfits Hbinder_fits
                    Hrecorded_fits Hmeet)
             _ _ Hp_kind). }
  pose proof (proj1 (Contract.class_add_equation_keeps F M Hfirst met_env
                       handler (Name_var p) met_type Value Hfits_met
                       Hmet_type_fits Hmet_kind Hp_met Hequation))
    as Hfits_handler.
  repeat (split; [ assumption | ]). exact Hfits_handler.
Qed.

(* The environment of the handler does not have [q]. *)
Lemma q_is_new : ~ Contract.knows M handler (Name_var q).
Proof. intros Hq. vm_compute in Hq. discriminate Hq. Qed.

(* The witness has no name from the start, so no simple is held equal
   to a variable that it has from the start. *)
Lemma every_class_is_local (te : Contract.tenv F) (s : simple) :
  Contract.local_class F M te s.
Proof. intros y Himported. exact (False_ind _ Himported). Qed.

(* The laws of the second class give: every valuation that the last
   environment admits gives the parameter the value of its argument. *)
Theorem parameter_holds_its_argument (statics : static_env)
    (valuation : env) :
  Contract.admits M statics valuation later ->
  lookup p valuation = lookup a valuation.
Proof.
  intros Hadmits.
  pose proof (Contract.second_first_class F M class_laws) as Hfirst.
  destruct calls_return
    as (_ & _ & _ & Hbinder & Hrecorded & Hmeet & Hequation & Hlater).
  destruct the_premises
    as (Hfits & _ & Hbinder_fits & Hrecorded_fits & _ & _ & _
        & Hfits_handler).
  exact (Contract.parameter_met_holds_its_argument F M
           (Contract.second_meet_with_alias F M class_laws)
           (Contract.class_meet_keeps F M Hfirst)
           (Contract.second_alias_made F M class_laws)
           (Contract.second_call_keeps_equal F M class_laws)
           (Contract.second_equal_forces F M class_laws)
           defined met_env handler later Contract.Width_sixty_four p (Var a)
           Value binder binder_type recorded met_type statics valuation
           Hfits Hbinder_fits Hrecorded_fits eq_refl eq_refl Hbinder
           Hrecorded Hmeet (or_introl (every_class_is_local met_env (Var p)))
           Hequation
           (Contract.Calls_step F M handler handler later
              (Contract.Calls_none F M handler) Hfits_handler
              (Contract.Step_variable F M handler later q Value
                 q_is_new Hlater))
           Hadmits).
Qed.

(* The binder states a tagged immediate that is not null, so the type
   that it gives is plain, and an alias type is plain. The laws of what
   is plain give: the environment of the handler is plain, and it has
   no variable that the environment with the parameter defined does
   not have. *)
Theorem handler_has_no_new_variable (y : variable) :
  Contract.plain_env M handler
  /\ (Contract.knows M handler (Name_var y) ->
      Contract.knows M defined (Name_var y)).
Proof.
  pose proof (Contract.second_first_class F M class_laws) as Hfirst.
  pose proof (Contract.class_plain_mild F M Hfirst) as Hmild.
  destruct calls_return
    as (_ & _ & _ & Hbinder & Hrecorded & Hmeet & Hequation & _).
  destruct the_premises
    as (Hfits & Hplain & Hbinder_fits & Hrecorded_fits & Hfits_met
        & Hmet_type_fits & Hp_met & _).
  destruct (Contract.class_plain_creators F M Hfirst)
    as (Hplain_alias & _ & _ & _ & _ & _ & _ & Hplain_binder & _).
  assert (Hstated : Contract.plain_subkind Value binder)
    by (right; right; right; left; reflexivity).
  pose proof (Hplain_binder Contract.Width_sixty_four Value binder
                binder_type Hstated Hbinder)
    as Hplain_binder_type.
  pose proof (Hplain_alias Value (Var a) recorded Hrecorded)
    as Hplain_recorded.
  destruct (Contract.class_meet_plain F M Hfirst defined met_env binder_type
              recorded met_type Value Hfits Hplain Hbinder_fits
              Hrecorded_fits
              (or_introl (conj Hplain_binder_type
                            (Hmild recorded Hplain_recorded)))
              eq_refl eq_refl Hmeet)
    as ((Hno_new_met & _) & Hkept).
  destruct (Hkept Hplain_binder_type Hplain_recorded)
    as (Hplain_met & Hplain_type).
  destruct (Contract.class_add_equation_plain F M Hfirst met_env handler
              (Name_var p) met_type Value Hfits_met Hplain_met Hmet_type_fits
              (Hmild met_type Hplain_type)
              (proj1 (proj2 (proj2 (Contract.class_meet_keeps F M Hfirst
                                      defined met_env binder_type recorded
                                      met_type Value Hfits Hbinder_fits
                                      Hrecorded_fits eq_refl eq_refl
                                      Hmeet))))
              Hp_met Hequation)
    as ((Hno_new & _) & Hplain_handler).
  split; [ exact (Hplain_handler Hplain_type) | ].
  intros Hy. exact (Hno_new_met y (Hno_new y Hy)).
Qed.

End Alias.

(* ======================================================================== *)
(* A handler with two parameters                                            *)
(* ======================================================================== *)

Module Two_parameters.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Definition a : variable := 1%positive.
Definition p : variable := 2%positive.
Definition q : variable := 3%positive.

(* The environment at the use has [a]. The two parameters are defined,
   and then [p] is given the alias type of [a]. *)
Definition use : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create a Value
    Name_mode.normal.

Definition defined : Typing_env.t :=
  Typing_env.add_variable_definition
    (Typing_env.add_variable_definition use p Value Name_mode.normal) q
    Value Name_mode.normal.

Definition argument_type : flambda_type := alias_type_of Value (Var a).

Definition typed : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel defined (Name_var p) argument_type
  with
  | Some te => te
  | None => defined
  end.

Lemma calls_return :
  Contract.create F Typing_env.create
  /\ Contract.add_variable F Typing_env.create a Value use
  /\ Contract.add_definitions_of_params F use [(p, Value); (q, Value)]
       defined
  /\ Contract.alias_type_of F Value (Var a) argument_type
  /\ Contract.add_equation F defined (Name_var p) argument_type typed.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* By the laws of the second class: the equation on [p], and an
   equation on [q] after it, are each in the domain of an equation. *)
Theorem parameters_in_domain :
  Contract.equation_in_domain F M defined (Name_var p) argument_type
  /\ Contract.equation_in_domain F M typed (Name_var q) argument_type.
Proof.
  pose proof One_use.laws as Hlaws.
  pose proof (Contract.second_first_class F M Hlaws) as Hclass.
  destruct calls_return as (Hcreate & Huse & Hdefined & Halias & Htyped).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & _ & Honly).
  assert (Hfresh_a : ~ Contract.knows M Typing_env.create (Name_var a))
    by (intros Hknown; exact (Honly _ Hknown)).
  destruct (Contract.class_add_variable F M Hclass Typing_env.create use a
              Value empty_static_env [] (Value_const (Tagged_immediate 0))
              Hfits0 Hfresh_a Huse)
    as (Hfits_use & _).
  assert (Hfresh :
    forall param : variable * flambda_kind,
      In param [(p, Value); (q, Value)] ->
      ~ Contract.knows M use (Name_var (fst param))).
  { intros param Hin Hknown.
    destruct (proj1 (Contract.second_add_variable_names F M Hlaws
                       Typing_env.create use a Value Huse) _ Hknown)
      as [Heq | Hbefore]; [ | exact (Honly _ Hbefore) ].
    destruct Hin as [<- | [<- | []]]; discriminate Heq. }
  assert (Hdistinct : NoDup (map fst [(p, Value); (q, Value)])).
  { constructor; [ intros [Heq | []]; discriminate Heq | ].
    constructor; [ intros [] | constructor ]. }
  pose proof (Contract.parameters_untyped F M
                (Contract.class_add_variable F M Hclass)
                (Contract.second_add_variable_names F M Hlaws)
                [(p, Value); (q, Value)] use defined Hfits_use Hdistinct
                Hfresh
                (Contract.second_add_definitions_of_params F M Hlaws use
                   defined [(p, Value); (q, Value)] Hdefined))
    as Huntyped.
  assert (Hq : Contract.untyped F M typed q Value).
  { apply (Contract.Untyped_alias F M defined typed q p Value Value (Var a)
             argument_type);
      [ exact (Huntyped (q, Value) (or_intror (or_introl eq_refl)))
      | exact (Huntyped (p, Value) (or_introl eq_refl))
      | discriminate | discriminate | exact Halias | exact Htyped ]. }
  split; left.
  - exists p, Value.
    split; [ reflexivity | ].
    split; [ exact (Huntyped (p, Value) (or_introl eq_refl)) | reflexivity ].
  - exists q, Value.
    split; [ reflexivity | ]. split; [ exact Hq | reflexivity ].
Qed.

End Two_parameters.

(* ======================================================================== *)
(* The variable of a Let of a simple                                        *)
(* ======================================================================== *)

Module Let_of_simple.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Definition a : variable := 1%positive.
Definition x : variable := 2%positive.
Definition y : variable := 3%positive.
Definition five : value := Value_const (Tagged_immediate 5).

(* [a] is defined. Then [let x = a]: the type of [a] in a term is
   asked, [x] is defined and given that type. Then [y] is defined, and
   the type of [x] in a term is asked. *)
Definition te : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create a Value
    Name_mode.normal.

Definition asked : flambda_type * simple :=
  match
    Typing_env.type_simple_in_term_exn te (Some Name_mode.normal) (Var a)
  with
  | Some (Some r) => r
  | Some None | None => (unknown Value, Var a)
  end.

Definition te1 : Typing_env.t :=
  Typing_env.add_variable_definition te x Value Name_mode.normal.

Definition te2 : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel te1 (Name_var x) (fst asked)
  with
  | Some te' => te'
  | None => te1
  end.

Definition later : Typing_env.t :=
  Typing_env.add_variable_definition te2 y Value Name_mode.normal.

Definition answer : flambda_type * simple :=
  match
    Typing_env.type_simple_in_term_exn later (Some Name_mode.normal) (Var x)
  with
  | Some (Some r) => r
  | Some None | None => (unknown Value, Var x)
  end.

Lemma calls_return :
  Contract.create F Typing_env.create
  /\ Contract.add_variable F Typing_env.create a Value te
  /\ Contract.type_simple_in_term F te (Var a) (fst asked, snd asked)
  /\ Contract.kind F (fst asked) Value
  /\ Contract.add_variable F te x Value te1
  /\ Contract.add_equation F te1 (Name_var x) (fst asked) te2
  /\ Contract.add_variable F te2 y Value later
  /\ Contract.type_simple_in_term F later (Var x) (fst answer, snd answer).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The witness answers [a] for [x]. *)
Theorem witness_answers_the_simple : snd answer = Var a.
Proof. vm_compute. reflexivity. Qed.

(* By the laws of the first class, whatever the witness answers: the
   simple answered for [x] in the last environment is not [x]. *)
Theorem let_variable_is_not_answered : snd answer <> Var x.
Proof.
  pose proof First_class.class_laws as Hclass.
  pose proof Constants.statics_are_valid as Hvalid.
  set (statics := empty_static_env) in *.
  destruct calls_return
    as (Hcreate & Hte & Hasked & Hkind & Hte1 & Hte2 & Hlater & Hanswer).
  destruct (Contract.class_create F M Hclass Typing_env.create Hcreate)
    as (Hfits0 & Hadmits0 & Honly).
  assert (Hnone : forall n : name, ~ Contract.knows M Typing_env.create n)
    by (intros n Hknown; exact (Honly n Hknown)).
  destruct (Contract.class_add_variable F M Hclass Typing_env.create te a
              Value statics [] five Hfits0 (Hnone _) Hte)
    as (Hfits & _ & _ & _ & _ & Hadmits).
  assert (Hadmitted : Contract.admits M statics [(a, five)] te)
    by exact (Hadmits
                (Hadmits0 statics []
                   (Contract.class_start F M Hclass statics Hvalid I))
                eq_refl).
  assert (Honly_a :
    forall n : name, Contract.knows M te n -> n = Name_var a).
  { intros n Hn.
    destruct (proj1 (Contract.slice_add_variable_names F M
                       (proj1 Constants.slices) Typing_env.create te a Value
                       Hte) n Hn)
      as [Heq | Hbefore]; [ exact Heq | exfalso; exact (Hnone n Hbefore) ]. }
  assert (Hfresh_x : ~ Contract.knows M te (Name_var x))
    by (intros Hx; discriminate (Honly_a _ Hx)).
  destruct (Contract.class_add_variable F M Hclass te te1 x Value statics
              [(a, five)] five Hfits Hfresh_x Hte1)
    as (Hfits1 & _ & _ & Hnames1 & Hkinds1 & _).
  destruct (Contract.term_type_in_later_environment F M
              (Contract.class_alias_type_of F M Hclass)
              (Contract.class_creators_usable F M Hclass)
              (Contract.class_type_simple_in_term F M Hclass)
              (Contract.slice_type_simple_in_term_alias F M
                 (proj1 Constants.slices))
              te te1 (Var a) (snd asked) (fst asked) statics [(a, five)]
              [(a, five)] five Hfits Hadmitted Hasked eq_refl Hfits1 Hnames1
              Hkinds1 eq_refl)
    as (_ & Husable).
  destruct (Contract.variable_defined_with_a_type F M
              (Contract.class_add_variable F M Hclass)
              (Contract.class_add_equation_keeps F M Hclass)
              (Contract.class_new_variable_equation F M Hclass) te te1 te2 x
              Value (fst asked) Hfits Hfresh_x Hte1 (proj1 Husable) Hkind
              Hte2)
    as (Hfits2 & Hnames2 & _).
  assert (Hfresh_y : ~ Contract.knows M te2 (Name_var y)).
  { intros Hy. destruct (proj1 (Hnames2 _) Hy) as [Heq | Hbefore].
    - discriminate Heq.
    - discriminate (Honly_a _ Hbefore). }
  destruct (Contract.class_add_variable F M Hclass te2 later y Value statics
              [] five Hfits2 Hfresh_y Hlater)
    as (Hfits_later & _).
  exact (Contract.let_variable_not_answered F M
           (Contract.class_passed_over_made F M Hclass)
           (Contract.class_call_keeps_passed_over F M Hclass)
           (Contract.class_passed_over_not_answered F M Hclass) te te1 te2
           later (Var a) (snd asked) (Var x) (snd answer) (fst asked)
           (fst answer) x Value statics [(a, five)] Hfits Hadmitted Hfresh_x
           Hasked Hkind Hte1 Hte2
           (Contract.Calls_step F M te2 te2 later
              (Contract.Calls_none F M te2) Hfits2
              (Contract.Step_variable F M te2 later y Value Hfresh_y
                 Hlater))
           Hfits_later Hanswer).
Qed.

End Let_of_simple.

(* ======================================================================== *)
(* The [Let] of [%untag_imm], an arm of a [Switch], and [%tag_imm]          *)
(* ======================================================================== *)

Module Untag.

Definition F : Contract.functions := Constants.F.
Definition M : Contract.meaning F := Constants.M.

Definition o : variable := 1%positive.
Definition u : variable := 2%positive.
Definition x : variable := 3%positive.
Definition k : flambda_kind := Naked_number Kind_naked_immediate.
Definition five : value := Value_const (Tagged_immediate 5).
Definition naked_five : value := Value_const (Naked_immediate 5).
Definition seven : value := Value_const (Tagged_immediate 7).

(* The environment has the variable [o], a value of which nothing is
   known. *)
Definition te : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create o Value
    Name_mode.normal.

(* What the witness answers for a simple in a term. *)
Definition asked_of (env : Typing_env.t) (s : simple)
    : flambda_type * simple :=
  match Typing_env.type_simple_in_term_exn env (Some Name_mode.normal) s with
  | Some (Some r) => r
  | Some None | None => (unknown Value, s)
  end.

(* [let u = %untag_imm o]: the type of [o] is asked, [u] is defined,
   and [meet_shape] is called with the shape of [u]. *)
Definition asked : flambda_type * simple := asked_of te (Var o).

Definition te1 : Typing_env.t :=
  Typing_env.add_variable_definition te u k Name_mode.normal.

Definition shape : flambda_type := tagged_immediate_alias_to u.

Definition te2 : Typing_env.t :=
  match
    Meet.meet_shape forgetful_join repaired_choices Constants.fuel te1
      (fst asked) shape
  with
  | Some (Or_bottom.Ok env) => env
  | Some Or_bottom.Bottom | None => te1
  end.

(* The arm of 5 of a [Switch] on [u]: the type of [u] is asked, and it
   is met with the type of the naked immediate 5. *)
Definition scrutinee : flambda_type * simple := asked_of te2 (Var u).

Definition arm_type : flambda_type := this_naked_immediate 5.

Definition arm_answer : flambda_type * Typing_env.t :=
  match
    Meet.meet forgetful_join repaired_choices Constants.fuel te2
      (fst scrutinee) arm_type
  with
  | Some (Or_bottom.Ok r) => r
  | Some Or_bottom.Bottom | None => (arm_type, te2)
  end.

(* [let x = %tag_imm u], after the first [Let]: the type of [u] is
   asked, [tag_immediate] makes a type of it, and [x] is defined and
   given that type. *)
Definition tagged : flambda_type := tag_immediate (fst scrutinee).

Definition te4 : Typing_env.t :=
  Typing_env.add_variable_definition te2 x Value Name_mode.normal.

Definition te5 : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel te4 (Name_var x) tagged
  with
  | Some env => env
  | None => te4
  end.

(* [let x = %tag_imm 7], of a naked constant, in the first
   environment. *)
Definition asked_constant : flambda_type * simple :=
  asked_of te (Const (Naked_immediate 7)).

Definition tagged_constant : flambda_type :=
  tag_immediate (fst asked_constant).

Definition te6 : Typing_env.t :=
  Typing_env.add_variable_definition te x Value Name_mode.normal.

Definition te7 : Typing_env.t :=
  match
    Flambda2_types.add_equation forgetful_join repaired_choices
      Constants.fuel te6 (Name_var x) tagged_constant
  with
  | Some env => env
  | None => te6
  end.

Lemma laws : Contract.first_slice F M.
Proof. exact (proj1 Constants.slices). Qed.

(* ----- The calls return. ------------------------------------------------- *)

Lemma untag_calls_return :
  Contract.create F Typing_env.create
  /\ Contract.add_variable F Typing_env.create o Value te
  /\ Contract.type_simple_in_term F te (Var o) (fst asked, snd asked)
  /\ Contract.kind F (fst asked) Value
  /\ Contract.add_variable F te u k te1
  /\ Contract.tagged_immediate_alias_to F u shape
  /\ Contract.meet_shape F te1 (fst asked) shape (Contract.Ok te2).
Proof.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ vm_compute; reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ]. split; [ reflexivity | ].
  vm_compute. reflexivity.
Qed.

Lemma arm_calls_return :
  Contract.type_simple_in_term F te2 (Var u) (fst scrutinee, snd scrutinee)
  /\ Contract.this_naked_immediate F 5%Z arm_type
  /\ Contract.meet F te2 (fst scrutinee) arm_type
       (Contract.Ok (fst arm_answer, snd arm_answer)).
Proof.
  split; [ vm_compute; reflexivity | ]. split; [ reflexivity | ].
  vm_compute. reflexivity.
Qed.

Lemma tag_calls_return :
  Contract.kind F (fst scrutinee) k
  /\ Contract.tag_immediate F (fst scrutinee) tagged
  /\ Contract.kind F tagged Value
  /\ Contract.add_variable F te2 x Value te4
  /\ Contract.add_equation F te4 (Name_var x) tagged te5.
Proof.
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ]. split; [ reflexivity | ].
  vm_compute. reflexivity.
Qed.

Lemma constant_calls_return :
  Contract.type_simple_in_term F te (Const (Naked_immediate 7))
    (fst asked_constant, snd asked_constant)
  /\ Contract.kind F (fst asked_constant) k
  /\ Contract.tag_immediate F (fst asked_constant) tagged_constant
  /\ Contract.kind F tagged_constant Value
  /\ Contract.add_variable F te x Value te6
  /\ Contract.add_equation F te6 (Name_var x) tagged_constant te7.
Proof.
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ]. split; [ reflexivity | ].
  vm_compute. reflexivity.
Qed.

(* Which variables the environments have, by computation. *)
Lemma names :
  ~ Contract.knows M te (Name_var u)
  /\ ~ Contract.knows M te (Name_var x)
  /\ ~ Contract.knows M te2 (Name_var x)
  /\ Contract.knows M te2 (Name_var o)
  /\ Contract.knows M te2 (Name_var u).
Proof.
  split; [ intros H; vm_compute in H; discriminate H | ].
  split; [ intros H; vm_compute in H; discriminate H | ].
  split; [ intros H; vm_compute in H; discriminate H | ].
  split; vm_compute; reflexivity.
Qed.

(* ----- What the laws give. ----------------------------------------------- *)

(* The first environment admits the valuation in which [o] is the
   tagged immediate 5; it has the invariant and it is plain. *)
Lemma first_environment (statics : static_env) :
  statics_valid statics ->
  Contract.fits M te
  /\ Contract.plain_env M te
  /\ Contract.admits M statics [(o, five)] te.
Proof.
  intros Hvalid. pose proof laws as Hlaws.
  destruct untag_calls_return as (Hcreate & Hte & _).
  destruct (Contract.slice_create F M Hlaws Typing_env.create Hcreate)
    as (Hfits0 & Hadmits0 & Honly).
  assert (Hfresh : ~ Contract.knows M Typing_env.create (Name_var o))
    by (intros Hknown; exact (Honly (Name_var o) Hknown)).
  destruct (Contract.slice_add_variable F M Hlaws Typing_env.create te o
              Value statics [] five Hfits0 Hfresh Hte)
    as (Hfits & _ & _ & _ & _ & Hadmits).
  split; [ exact Hfits | ]. split.
  - exact (proj1 (Contract.slice_plain_env_kept F M Hlaws) Typing_env.create
             te o Value Hte
             (Contract.slice_create_plain F M Hlaws I Typing_env.create
                Hcreate)).
  - exact (Hadmits
             (Hadmits0 statics []
                (Contract.slice_start F M Hlaws statics Hvalid I))
             eq_refl).
Qed.

(* By the laws: after [let u = %untag_imm o], the environment admits a
   valuation in which [o] is the tagged immediate 5 and [u] the naked
   immediate 5. It has the invariant and it is plain. The laws do not
   say how the environment holds that [o] is the tagged immediate of
   [u]. *)
Theorem untag_keeps_the_number (statics : static_env) :
  statics_valid statics ->
  exists valuation : env,
    Contract.admits M statics valuation te2
    /\ lookup o valuation = Some five
    /\ lookup u valuation = Some naked_five
    /\ Contract.fits M te2
    /\ Contract.plain_env M te2.
Proof.
  intros Hvalid. pose proof laws as Hlaws.
  destruct untag_calls_return
    as (_ & _ & Hasked & Hkind & Hte1 & Hshape & Hte2).
  destruct names as (Hfresh_u & _ & _ & Hknows_o & Hknows_u).
  destruct (first_environment statics Hvalid) as (Hfits & Hplain & Hadmits).
  destruct (Contract.slice_add_variable F M Hlaws te te1 u k statics
              [(o, five)] naked_five Hfits Hfresh_u Hte1)
    as (_ & Hknows1_u & _ & Hnames1 & _).
  destruct (Contract.untag_let_step F M
              (Contract.slice_kind_returns F M Hlaws)
              (Contract.slice_alias_type_of F M Hlaws)
              (Contract.slice_creators_usable F M Hlaws)
              (Contract.slice_add_variable F M Hlaws)
              (Contract.slice_type_simple_in_term F M Hlaws)
              (Contract.slice_type_simple_in_term_alias F M Hlaws)
              (Contract.slice_meet F M Hlaws)
              (Contract.slice_meet_keeps F M Hlaws)
              (Contract.slice_plain_mild F M Hlaws)
              (Contract.slice_plain_creators F M Hlaws)
              (Contract.slice_plain_env_kept F M Hlaws)
              (Contract.slice_meet_plain F M Hlaws)
              (Contract.slice_meet_shape F M Hlaws)
              (Contract.slice_tagged_immediate_alias_to F M Hlaws)
              (Contract.slice_tagged_immediate_alias_to_kind F M Hlaws)
              (Contract.slice_tagged_immediate_alias_to_usable F M Hlaws)
              (Contract.slice_tagged_immediate_alias_to_plain F M Hlaws)
              te te1 (Var o) (snd asked) (fst asked) shape u
              (Contract.Ok te2) statics [(o, five)] 5%Z Hfits Hplain Hvalid
              Hadmits Hfresh_u Hasked Hkind eq_refl Hte1 Hshape Hte2)
    as (te' & valuation & Hsame & Hextended & Hadmits2 & _ & Hfits2
        & Hplain2 & _).
  injection Hsame as <-.
  exists valuation. split; [ exact Hadmits2 | ].
  assert (Hknows_te_o : Contract.knows M te (Name_var o))
    by (vm_compute; reflexivity).
  split; [ rewrite (Hextended o (Hnames1 (Name_var o) Hknows_te_o));
           reflexivity | ].
  split; [ rewrite (Hextended u Hknows1_u); reflexivity | ].
  split; [ exact Hfits2 | exact Hplain2 ].
Qed.

(* By the laws: the meet at the arm of 5 does not answer bottom, and
   the environment that it answers admits a valuation in which [u] is
   the naked immediate 5 and [o] the tagged immediate 5. No law of the
   shape is used: the environment after the [Let] is plain. *)
Theorem arm_is_taken (statics : static_env) :
  statics_valid statics ->
  exists valuation : env,
    Contract.admits M statics valuation (snd arm_answer)
    /\ lookup o valuation = Some five
    /\ lookup u valuation = Some naked_five.
Proof.
  intros Hvalid. pose proof laws as Hlaws.
  destruct arm_calls_return as (Hscrutinee & Harm_type & Harm).
  destruct names as (_ & _ & _ & Hknows_o & Hknows_u).
  destruct (untag_keeps_the_number statics Hvalid)
    as (valuation2 & Hadmits2 & Ho & Hu & Hfits2 & Hplain2).
  destruct (Contract.switch_arm_in_plain_environment F M
              (Contract.slice_kind_returns F M Hlaws)
              (Contract.slice_alias_type_of F M Hlaws)
              (Contract.slice_creators_usable F M Hlaws)
              (Contract.slice_more_creators_usable F M Hlaws)
              (Contract.slice_type_simple_in_term F M Hlaws)
              (Contract.slice_type_simple_in_term_alias F M Hlaws)
              (Contract.slice_these_naked_immediates F M Hlaws)
              (Contract.slice_this_naked_immediate F M Hlaws)
              (Contract.slice_meet F M Hlaws)
              (Contract.slice_meet_keeps F M Hlaws)
              (Contract.slice_meet_ok_one_kind F M Hlaws)
              (Contract.slice_plain_mild F M Hlaws)
              (Contract.slice_plain_creators F M Hlaws)
              (Contract.slice_meet_plain F M Hlaws)
              te2 (Var u) (snd scrutinee) (fst scrutinee) arm_type 5%Z
              (Contract.Ok (fst arm_answer, snd arm_answer)) statics
              valuation2 Hfits2 Hplain2 Hvalid Hadmits2 Hscrutinee Harm_type
              Harm Hu)
    as (t & te' & valuation & Hsame & Hextended & Hadmits3 & _).
  injection Hsame as _ <-.
  exists valuation. split; [ exact Hadmits3 | ].
  split; [ rewrite (Hextended o Hknows_o); exact Ho
         | rewrite (Hextended u Hknows_u); exact Hu ].
Qed.

(* By the laws: after [let x = %tag_imm u], the environment admits a
   valuation in which [x] holds the value of [o] again. The equation
   is in its domain because [x] is new. *)
Theorem tagged_again_is_the_argument (statics : static_env) :
  statics_valid statics ->
  exists valuation : env,
    Contract.admits M statics valuation te5
    /\ lookup o valuation = Some five
    /\ lookup x valuation = Some five
    /\ Contract.plain_env M te5.
Proof.
  intros Hvalid. pose proof laws as Hlaws.
  destruct arm_calls_return as (Hscrutinee & _).
  destruct tag_calls_return as (Hkind_u & Htagged & Hkind & Hte4 & Hte5).
  destruct names as (_ & _ & Hfresh_x & Hknows_o & _).
  destruct (untag_keeps_the_number statics Hvalid)
    as (valuation2 & Hadmits2 & Ho & Hu & Hfits2 & Hplain2).
  destruct (Contract.slice_add_variable F M Hlaws te2 te4 x Value statics
              valuation2 five Hfits2 Hfresh_x Hte4)
    as (_ & Hknows4_x & _ & Hnames4 & _).
  destruct (Contract.tag_let_step F M
              (Contract.slice_kind F M Hlaws)
              (Contract.slice_alias_type_of F M Hlaws)
              (Contract.slice_creators_usable F M Hlaws)
              (Contract.slice_add_variable F M Hlaws)
              (Contract.slice_type_simple_in_term F M Hlaws)
              (Contract.slice_type_simple_in_term_alias F M Hlaws)
              (Contract.slice_add_equation F M Hlaws)
              (Contract.slice_add_equation_keeps F M Hlaws)
              (Contract.slice_plain_mild F M Hlaws)
              (Contract.slice_plain_env_kept F M Hlaws)
              (Contract.slice_add_equation_plain F M Hlaws)
              (Contract.slice_tag_immediate F M Hlaws)
              (Contract.slice_tag_immediate_usable F M Hlaws)
              (Contract.slice_tag_immediate_plain F M Hlaws)
              te2 te4 te5 (Var u) (snd scrutinee) (fst scrutinee) tagged x
              Value statics valuation2 5%Z Hfits2 Hvalid Hadmits2 Hfresh_x
              Hscrutinee Hkind_u Hu Htagged Hkind Hte4 Hte5)
    as (valuation & Hextended & Hadmits5 & _ & _ & Hplain5).
  exists valuation. split; [ exact Hadmits5 | ].
  split; [ rewrite (Hextended o (Hnames4 _ Hknows_o)); exact Ho | ].
  split; [ rewrite (Hextended x Hknows4_x); cbn; reflexivity | ].
  exact (Hplain5 Hplain2).
Qed.

(* By the laws: after [let x = %tag_imm 7], the environment admits a
   valuation in which [x] is the tagged immediate 7. *)
Theorem tagged_constant_is_seven (statics : static_env) :
  statics_valid statics ->
  exists valuation : env,
    Contract.admits M statics valuation te7
    /\ lookup x valuation = Some seven
    /\ Contract.plain_env M te7.
Proof.
  intros Hvalid. pose proof laws as Hlaws.
  destruct constant_calls_return
    as (Hasked & Hkind_c & Htagged & Hkind & Hte6 & Hte7).
  destruct names as (_ & Hfresh_x & _).
  destruct (first_environment statics Hvalid) as (Hfits & Hplain & Hadmits).
  destruct (Contract.slice_add_variable F M Hlaws te te6 x Value statics
              [(o, five)] seven Hfits Hfresh_x Hte6)
    as (_ & Hknows6_x & _).
  destruct (Contract.tag_let_step F M
              (Contract.slice_kind F M Hlaws)
              (Contract.slice_alias_type_of F M Hlaws)
              (Contract.slice_creators_usable F M Hlaws)
              (Contract.slice_add_variable F M Hlaws)
              (Contract.slice_type_simple_in_term F M Hlaws)
              (Contract.slice_type_simple_in_term_alias F M Hlaws)
              (Contract.slice_add_equation F M Hlaws)
              (Contract.slice_add_equation_keeps F M Hlaws)
              (Contract.slice_plain_mild F M Hlaws)
              (Contract.slice_plain_env_kept F M Hlaws)
              (Contract.slice_add_equation_plain F M Hlaws)
              (Contract.slice_tag_immediate F M Hlaws)
              (Contract.slice_tag_immediate_usable F M Hlaws)
              (Contract.slice_tag_immediate_plain F M Hlaws)
              te te6 te7 (Const (Naked_immediate 7)) (snd asked_constant)
              (fst asked_constant) tagged_constant x Value statics
              [(o, five)] 7%Z Hfits Hvalid Hadmits Hfresh_x Hasked Hkind_c
              eq_refl Htagged Hkind Hte6 Hte7)
    as (valuation & Hextended & Hadmits7 & _ & _ & Hplain7).
  exists valuation. split; [ exact Hadmits7 | ].
  split; [ rewrite (Hextended x Hknows6_x); cbn; reflexivity | ].
  exact (Hplain7 Hplain).
Qed.

(* By computation, of this witness: after the first [Let] the
   environment has, for [o], the shape of [u]. This is one of the
   three ways; no law says it. *)
Theorem the_argument_stores_the_shape :
  Typing_env.find te2 (Name_var o) (Some Value) = Some shape.
Proof. vm_compute. reflexivity. Qed.

End Untag.
