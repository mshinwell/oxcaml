(* A DRAFT, in scratch, number 32, of the contract of the types library:
   what Simplify expects of the functions of
   middle_end/flambda2/types/flambda2_types.mli.

   Nothing here is in the tree. The plan is
   tmp/PLAN/rearr/types-contract/TYPES-CONTRACT-PLAN-3.md. The pages
   WITNESS-MODEL-2.md (with draft 5), WITNESS-MODEL-3.md (with draft
   6), WITNESS-MODEL-4.md (with draft 7), WITNESS-MODEL-5.md (with
   draft 8), WITNESS-MODEL-6.md (with draft 9), WITNESS-MODEL-7.md
   (with draft 10), WITNESS-MODEL-8.md (with draft 11),
   WITNESS-MODEL-9.md (with draft 12), WITNESS-MODEL-10.md (with draft
   13), WITNESS-MODEL-11.md (with draft 14), WITNESS-MODEL-12.md (with
   draft 15), WITNESS-MODEL-13.md (with draft 16), WITNESS-MODEL-14.md
   (with draft 17), WITNESS-MODEL-15.md (with draft 18),
   WITNESS-MODEL-16.md (with draft 19), WITNESS-MODEL-17.md (with
   draft 20), WITNESS-MODEL-18.md (with draft 21), WITNESS-MODEL-19.md
   (with draft 22), WITNESS-MODEL-20.md (with draft 23),
   WITNESS-MODEL-21.md (with draft 24), WITNESS-MODEL-22.md (with
   draft 25), WITNESS-MODEL-23.md (with draft 26), WITNESS-MODEL-24.md
   (with draft 27), WITNESS-MODEL-25.md (with draft 28),
   WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md (with
   draft 30), WITNESS-MODEL-28.md (with draft 31) and
   WITNESS-MODEL-29.md, beside this file, say which laws the model's
   library has.

   WHICH LIBRARY. The contract is of the library as it runs with
   -flambda2-join-algorithm n-way and -flambda2-join-sharing structural
   (the decision of the owner): the meet and the join of
   types/meet_and_n_way_join.ml and types/env/join_env.ml. Nothing is
   said of the binary meet and join. The laws of the meet and of the join
   say that no value is lost; no law says how exact an answer is.

   THE CONTRACT IS THE GUARDED RECORDS: [guarded_first_slice],
   [guarded_join_slice], [guarded_first_class_slice] and
   [guarded_second_class_slice]. They are what a witness is asked for
   ([guarded_witness]). In them six laws have the premise
   [resolves_nothing]: the library was given a resolver that answers
   no type for a name of another unit. THE RECORDS WITH THE NAMES OF
   THE DRAFTS BEFORE ([first_slice], [join_slice],
   [first_class_slice], [second_class_slice]) ARE WHAT A CLIENT WITH A
   QUIET LOADER HAS: under that premise each follows from its guarded
   record ([first_slice_of_guarded] and the three lemmas beside it).
   SIX OF THEIR LAWS ARE FALSE OF THE COMPILER WHERE THE LOADER
   ANSWERS TYPES: [law_add_equation_keeps], [law_meet_keeps],
   [law_add_env_extension_keeps], [law_add_is_int_relation_keeps],
   [law_add_get_tag_relation_keeps] and [law_join_keeps]. The comment
   of the first says why. THE RULE FOR A CLIENT: a theorem that is
   shown as a result about the compiler takes the GUARDED record, and
   [resolves_nothing] as a premise with its own name. It never takes a
   record of the drafts before alone: a theorem that takes such a
   record, and not [resolves_nothing], says nothing of the compiler.
   [resolves_nothing] is one premise on the meaning, the same in the
   six laws and in the four lemmas, so a theorem states it once.

   THE DOMAINS. The compiler's n-way meet drops a case that holds the
   value where it joins, inside, the environments of two cases
   (overnight-8dec/stream-b/b3/CARRIED-ON-THE-COMPILER-1.md, a run). So
   each law of the values of a call that goes through the meet is
   stated in a DOMAIN, in which a join inside the meet, where it runs,
   has nothing to join:
   [law_add_equation] for a variable that the environment has given no
   type since it was defined ([untyped]), or a mild type in a plain
   environment ([equation_in_domain]); [law_meet] and
   [law_meet_bottom] for a plain type and a mild type in a plain
   environment, or a type that a binder gives where it states nothing
   ([meet_in_domain]); [law_add_env_extension] for the extension with
   no equation ([extension_in_domain]); [law_join] for one use, with a
   plain fork and a plain use ([join_in_domain]). The records
   [first_slice], [join_slice], [first_class_slice] and
   [second_class_slice] have these laws. THE LAWS WITH NO DOMAIN
   ([law_add_equation_unrestricted], [law_meet_unrestricted],
   [law_meet_bottom_unrestricted], [law_add_env_extension_unrestricted],
   [law_join_unrestricted]) AND THE LAWS OF THE VALUES OF THE TWO
   RELATIONS ARE IN A RECORD OF THEIR OWN, [unrestricted_slice]: THEY
   ARE TRUE OF THE MODEL'S WITNESS, AND OF THE COMPILER ONLY AFTER ITS
   N-WAY MEET IS MENDED. The laws that say which names an answer has,
   and what it holds equal, have no domain.

   THE SHAPE OF A TAGGED IMMEDIATE. For [let u = %untag_imm o]
   Simplify calls two functions more
   (simplify/simplify_unary_primitive.ml, lines 170 to 186;
   simplify/simplify_common.ml, lines 56 to 72):
   [tagged_immediate_alias_to], which makes the type of the tagged
   immediate whose number the variable u holds, and [meet_shape],
   which meets the type of o with that type. [law_meet_shape] says
   that [meet_shape] is the meet with the type answered dropped, so
   the laws of the meet are its laws. THE TYPE THAT
   [tagged_immediate_alias_to] MAKES IS PLAIN
   ([law_tagged_immediate_alias_to_plain]). So the meet of that [Let]
   is in the plain part of [meet_in_domain], the environment that it
   answers is plain, and the meet at an arm of a [Switch] on u is in
   the same part ([untag_let_step],
   [switch_arm_in_plain_environment]). The answer holds "o is the
   tagged immediate of u" in one of three ways
   (tmp/PLAN/rearr/types-contract/untag-imm-read-1/UNTAG-IMM-READ-1.md,
   a reading); the laws do not say which, and a client does not need
   it. FOR [let x = %tag_imm n] Simplify calls [tag_immediate] on the
   type of n in a term, which is an alias type, and gives the type
   made to x (simplify/simplify_unary_primitive.ml, lines 208 to 216).
   That type is plain too ([law_tag_immediate_plain]); the equation is
   in its domain because x is new ([tag_let_step]).
   THE RANGE CROSSES THESE TWO [Let]s. [law_range_meet] and
   [law_range_add_equation] ask that the numbers of the types are in
   range, and two laws of the range say that of the type that
   [tagged_immediate_alias_to] makes, and of the type that
   [tag_immediate] makes of the alias type of a simple in range
   ([law_range_tagged_immediate_alias_to],
   [law_range_tag_immediate]). So [env_numbers_in_range] of the answer
   is concluded ([meet_shape_in_range],
   [tag_immediate_equation_in_range]).

   THE RESOLVER. A typing environment of the compiler holds a
   resolver, which the client gives where the environment is created
   and which every answer keeps (types/env/typing_env.ml, lines 346 to
   360). A look-up asks it for a name that the map of the environment
   does not hold and whose unit is not the current unit (lines 408 to
   472). [resolves_nothing] is that it answers no type for a name of
   another unit. The environment of the predefined exceptions, which
   the loader of the compiler always holds, has no type for any name.
   WHICH LAWS NEED IT, by a reading of the laws of
   [first_class_slice], of the two records of the range and of the
   join of one use
   (tmp/PLAN/rearr/types-contract/resolver-laws-1/RESOLVER-LAWS-1.md;
   not proved):
   - [law_find_kind] HAS IT AS A PREMISE: where the resolver answers a
     type for the name, the look-up does not compare the kind of that
     type with the kind asked. For a variable that the environment
     stores, [law_find_kind_stored] has the same conclusion with no
     premise on the resolver.
   - THE LAWS OF A PLAIN ENVIRONMENT ARE GUARDED BY IT.
     [law_create_plain] has it as a premise, and no other law gives
     [plain_env] of an environment but from [plain_env] of another.
     With another resolver a first environment may have, for a name of
     another unit, a type that is not flat (lines 431 to 468), and a
     meet with the alias type of the name opens it. The laws are
     [law_add_equation_plain], [law_meet_plain], the laws of the join
     of one use that have its domain, and the plain part of the
     domains of [law_add_equation], [law_meet] and [law_meet_bottom].
     In the other part of those three domains the type that the
     resolver answers is not opened.
   - SIX LAWS HAVE IT AS A PREMISE IN THE CONTRACT, for [fits] of the
     answer: the six of the paragraph THE CONTRACT IS THE GUARDED
     RECORDS. Where the resolver answers the environment of another
     unit, an alias of two variables of that unit breaks the order of
     the aliases (tmp/PLAN/rearr/types-contract/
     alias-of-two-imported-1/ALIAS-OF-TWO-IMPORTED-1.md).
   - THE LAWS OF THE RANGE DO NOT DEPEND ON IT BY THE READING AT
     [range_meaning]: there both predicates are true of every
     environment and of every type. Read of the map of an environment
     only, five would depend: [law_range_find], [law_range_meet],
     [law_range_join_one_use_no_domain] and the two laws of the
     provers.
   - NO OTHER LAW OF THOSE RECORDS DEPENDS ON WHAT IT ANSWERS: the
     calls of the law do not reach the resolver, or what is answered
     cannot change what the law concludes.
   - [law_alias_made], WHICH IS NOT IN THOSE RECORDS, HAS A PREMISE OF
     ITS OWN, on the classes of the two that are made equal
     ([local_class]). The compiler drops an alias of two variables of
     one other unit where the resolver answers no environment for that
     unit. [resolves_nothing] does not shut that case out: it is that
     case.
   - THE RESOLVER OF ONE ENVIRONMENT. [resolves_nothing] is of the
     witness: one resolver for every environment. A client that speaks
     of the resolver that an environment holds has a record of its
     own, [resolver_meaning], with the laws of [quiet_slice]: the first
     environment is quiet under [resolves_nothing], and a call answers
     an environment with the resolver of its argument. No record that
     was there before has a new field for it.

   THE TREE AND THE LINES. The contract is of the compiler at
   98737d9332, on the branch flambda2-rocq-rearrange: the branch
   flambda2-compiler-fixes (437819a0bf, with the commits of the fixes
   up to d61b54f41d) and the commits of the Rocq work on it. THE LINES
   CITED HERE ARE THOSE OF THE SOURCES AT 98737d9332. In types/ these
   sources differ from those at d61b54f41d in six files, by 82 lines
   added and 3 removed (git diff --stat).

   THE FORM. A library is given as an IMPLEMENTATION: each function as it
   is called ([implementation]), with what it is for a call to return
   ([calls]). The contract speaks of the GRAPH of the implementation
   ([graph]): the relation between the arguments of a call and each
   answer that the call returns. So every return of the library is in
   the graph, and a witness cannot leave a return out.

   A witness of the contract is an implementation, a value of [meaning]
   for its graph, and a proof of each law. Four laws say that a call
   returns: [create], [unknown] at each kind, [kind] of each type
   ([law_kind_returns]), and [machine_width] of each environment
   ([law_machine_width_returns]). With the first two a witness has an
   environment and a type, so its implementation is not one that never
   returns. No other law says that a call returns. [returns] is
   given with the implementation: for the port it must be the relation
   of the runs of the port's monad, and a witness is not free to choose
   it.

   THE MEANING IS OF THE WITNESS. [has_type] says which values a type
   holds. [admits] says which valuations an environment admits, under a
   static environment that is valid ([law_admits_valid_statics]), and
   [respected] says that a valuation respects the relations that a type
   names (for the compiler: the scrutinee of a [Get_tag] relation is a
   block). [starts] says which valuations are admitted before anything
   is defined, and [imported] which names the library has from the
   start. [agree] says that a static environment gives the names of
   other units values of the types that the library has for them; the
   law of the start holds under it, and [law_agree_quiet] says that it
   holds of every static environment where the resolver answers no
   type for a name of another unit. [fits] is the invariant of an
   environment that the witness
   keeps, [type_fits] is what the witness asks of a type that it is
   given in an environment, and [kind_in] is the kind at which the
   environment has a name. [knows] is of a name at any name mode;
   [in_terms] is of a variable that may occur in a term simplified under
   the environment (for the compiler: [Typing_env.mem] at the name mode
   [Name_mode.normal]). [stores] is of a variable that is in the map of
   names to types of the environment: one that a call has defined
   there, or a variable of another unit that an equation has put there
   (types/env/typing_env.ml, lines 794 to 807). The terms of the first
   classes have no variable of another unit. The compiler's [mem]
   answers [true] also for a variable of another unit that the map does
   not have, so [knows], which the law of [mem] ties to it, may hold of
   more variables; what is asked of the values of the variables
   ([valued], [brought_in_known]) is asked of the variables that are
   stored. A variable that may occur in terms is stored
   ([law_in_terms_stored]). [joinable] is what the witness asks of the
   environment at a fork, of the context of a join and of one of its
   uses, besides the invariant of each. A user of the contract reads
   them only through the laws.

   THE JOIN. [cut_and_n_way_join] (flambda2_types.mli, line 343) joins
   the environments of the uses of a continuation: the places that jump
   to it. The relation takes the environment at the fork (where the
   continuation is defined, before its body), the context of the call
   and the uses, each with the identifier of its use. The CONTEXT
   ([join_context]) stands for what the call takes besides: the scope to
   cut after, the parameters, the symbols of the constants lifted in the
   uses and the names allowed besides. [joinable] says how the fork and
   a use stand to it. The ANALYSIS is given by what the two folds of the
   mli visit
   (lines 327 and 336): [created_at_join] relates an analysis to the
   variables that the folds report, each with its kind and, for each use
   at which the fold gives a definition of it, the simple that defines
   it there. The folds do not report every variable that the join made:
   they report a variable that has, at every use where it stands for
   something, a simple that may occur in terms there
   (types/env/join_env.ml, lines 1913 to 1938 and 2012 to 2037).
   [kept_defined_at_uses] is a test of an analysis, which the mli does
   not have: the law of the values of the join is for the answers on
   which it returns [true]. For the model it says that each variable
   that the analysis has a definition for, and that the fork does not
   have, has a definition at each use that is not bottom.

   A use may have variables that the fork does not have: the body of the
   continuation binds them before the use. The fork may have variables
   that no use has (types/join_levels.ml, lines 22 to 27). The join may
   bring a variable of a use into its answer. The law of the values of
   the join is for a use that stores every variable that the join
   brought in ([brought_in_known]); a join of one use is such a join.
   The answer of a join of one use, in the domain, has no variable but
   those of the fork and of the use ([law_join_one_use_variables]), and
   is plain ([law_join_one_use_plain]).

   VALUED. The law of the values of the join asks, of the use and of
   the fork, that the valuation is [valued]: every variable that the
   environment stores holds a value, and every block that a symbol holds,
   or a variable that the environment stores, has a tag that a relation
   may name. Each law that gives a valuation for the environment that a
   call answers also says that it is valued there, if the first
   valuation was valued in the first environment. A client has it at
   the start ([valued_at_the_start]) where the static environment gives
   every symbol a block with such a tag, and keeps it at a new variable
   ([valued_after_add_variable]) where the value given is such a block
   or no block. A valuation that is valued gives a value to every
   variable that may occur in terms ([valued_in_terms]), and so to the
   argument that Simplify passes for a reported variable
   ([reported_argument_has_a_value]).

   HELD EQUAL. [holds_equal] says that an environment holds two simples
   equal (for the compiler: the two are in one class of the aliases of
   the environment, or the environment is bottom). An equation that
   gives a name the alias type of a simple makes the environment
   answered hold the two equal ([law_alias_made]), where one of the two
   is held equal to no variable that the library has from the start
   ([local_class]) or the environment holds every two simples equal
   ([holds_all_equal]). A variable that the environment has given no
   type has that premise ([law_untyped_alone]). The calls of
   [call_step] keep what is held equal ([law_call_keeps_equal]): the
   answer of a join holds equal what the fork holds equal. So
   do the calls that answer the environment unchanged. Two simples that
   are held equal have one value under every valuation that the
   environment admits ([law_equal_forces]). So every valuation that a
   later environment admits gives the name the value of the simple
   ([alias_holds_later]). Simplify meets the type of an argument, which
   is an alias type, before it gives it to a parameter
   (simplify/env/continuation_uses_env.ml, lines 75 to 88;
   simplify/join_points.ml, lines 286 to 301): a meet with an alias
   type answers that type ([law_meet_of_alias], [law_meet_with_alias],
   [recorded_type_is_the_alias], [parameter_met_holds_its_argument]).

   PASSED OVER. [passed_over] says that an environment passes a
   variable over (for the compiler: the variable may not occur in
   terms, or it is not canonical and an alias of it that was defined
   before it may occur in terms). Simplify, at a [Let] of a simple,
   asks the type of the simple in a term, defines the variable of the
   [Let] and gives it that type: the environment answered passes the
   variable over ([law_passed_over_made]). The calls of [call_step]
   keep what is passed over ([law_call_keeps_passed_over]), and so do
   the calls that answer the environment unchanged. A variable that is
   passed over is not the simple that [type_simple_in_term] or
   [get_canonical_simple] answers ([law_passed_over_not_answered]). So
   the variable of such a [Let] is in no term that Simplify makes
   later from what these two answer ([let_variable_not_answered]).

   A NEW VARIABLE. Simplify defines the variable of a [Let] and then
   gives it a type. The environment answered has that variable and the
   names that the first had, and no other
   ([law_new_variable_equation], [variable_defined_with_a_type]); with
   the values, [let_step_admitted]. So does an equation on a variable
   that the environment has given no type ([law_untyped_equation]): a
   parameter of a handler, which Simplify defines with the others
   before it gives each its type ([parameters_untyped]); that holds of
   the parameters whose binders state no subkind (the comment at
   [untyped]). No law says,
   with no premise, that another equation or a meet brings in no
   variable: the compiler's meet may define variables. An answer may
   newly store a variable that the library has from the start
   ([imported]): for the compiler, a variable of another unit that a
   type names.

   PLAIN AND MILD. [plain_env] says that an environment is plain, and
   [plain] and [mild] that a type is plain, or mild. For the compiler a
   plain type is a FLAT type, one that the creators named below make,
   and not every type with one case (the comment before
   [law_plain_mild]). A meet of a plain
   type with a mild type, and an equation of a mild type, in a plain
   environment, bring in no variable ([law_meet_plain],
   [law_add_equation_plain]); where the types are plain the
   environment answered is plain. The first environment is plain
   ([law_create_plain]) where the resolver that the library was given
   answers no type for a name of another unit ([resolves_nothing]): a
   first environment of the compiler may have, for such a name, a type
   that is not flat. A new variable and a new symbol keep an
   environment plain ([law_plain_env_kept]); the types of the creators
   of the first classes are plain, and that of a binder
   for some of what it may state ([law_plain_creators],
   [plain_subkind]). A meet with a type that a binder gives where it
   states nothing (a value of the subkind that states nothing, or a
   naked number) brings in no variable, whatever the other type and the
   environment are ([law_meet_binder_states_nothing]).

   BY THE LAWS. A user of the contract goes by what [has_type] holds,
   what [admits] admits and what [type_simple_in_term] answers, and not
   by the form of an environment: the type of one number may be the
   alias type of the constant, and an equation of an alias type may be
   kept as an alias.

   THE NUMBERS. [this_tagged_immediate] takes an integer, and
   [these_tagged_immediates] and [these_naked_immediates] take a list of
   integers for the set of the compiler. The port's implementation takes
   an integer to the machine integer of the target only if it is in
   range, and does not return otherwise: it must not wrap.

   THE WIDTH. [Typing_env.create] of the compiler takes the machine
   width of the target (line 167). Here [create] takes nothing: a
   witness is of one width, which its meaning gives ([target_width]),
   and [machine_width] answers that width. The laws of
   [unknown_with_subkind] that speak of the meaning are for a call at
   that width. [create_at] is the compiler's call, with its width
   named. It may answer at every width, as the compiler's does. What
   it answers at the width of the witness, [create] answers
   ([law_create_at]), and [machine_width] answers the width named for
   what it answers ([law_create_at_width]). That a client starts at the
   width of the witness is a fact of the client: no law gives it.

   THE SUBKINDS. [unknown_with_subkind] takes a kind and what a binder
   states besides ([param_subkind] of the model: whether the value may
   be null, and its subkind). Its allocation mode is not given. The law
   goes one way: every value of the kind that is of what the binder
   states ([value_at] of the model) has the type.

   THE FIRST CLASS. [first_class_slice] has the laws of the functions
   that Simplify calls for the first class of terms of its first theorem
   (overnight-8dec/TYPES-LAWS-OF-THE-FIRST-CLASS-1.tsv), the laws of
   an equation on a new variable and on a variable that has no type
   yet, the laws of what is plain, the laws of a variable that is
   passed over, the two laws of one kind of the meet, and the law that
   the type answered for a simple of a term is an alias type
   ([law_type_simple_in_term_alias]), the law that [kind] returns
   ([law_kind_returns]), the law that [machine_width] returns
   ([law_machine_width_returns]), and the two laws of [create_at]. Of
   the functions that it calls there,
   [Typing_env.code_age_relation] (line 250) has a field and no law:
   Simplify only carries its answer. One function has no field:
   [Typing_env.notify_test_observer] (line 295), which reports an
   environment to a test and answers nothing. It is of the line of the
   Rocq work only: the tip of the branch of the fixes (d61b54f41d) does
   not have it.

   THE SECOND CLASS. [second_class_slice] has the laws of the first
   class and those of a continuation and its uses: the law that the type
   answered for a simple of a term is an alias type
   ([law_type_simple_in_term_alias]), the join, the law that the test
   of the analysis answers [true] for one use
   ([law_kept_defined_at_one_use]), the law that the folds report no
   variable for one use ([law_one_use_reports_nothing]), what makes a
   use joinable
   ([law_joinable], [made_from]), and the calls that Simplify
   makes on the fork and on the environment of the handler
   ([increment_scope], [bump_current_level_scope],
   [with_code_age_relation], [add_definitions_of_params],
   [add_env_extension], [get_canonical_simple], [find_params]). It has
   also the law that a variable that may occur in terms is stored
   ([law_in_terms_stored]), the laws of what an environment holds
   equal, and the laws of [unknown]: Simplify gives
   the type unknown to the result of [Opaque_identity]
   (simplify/simplify_unary_primitive.ml, lines 729 to 731).
   [current_scope] and [code_age_relation] have a field and no law:
   Simplify only carries their answers. [Typing_env.aliases_of_simple]
   (line 279) has no field: Simplify does not use its answer there.

   THE RANGE OF THE NUMBERS. Simplify puts the simple that
   [type_simple_in_term] answers into the term that it builds, and the
   numbers of that term must be in range. The laws above give that
   only in an environment that admits a valuation in range. So a
   library gives, beside its meaning, two predicates
   ([range_meaning]): the numbers of an environment are in range, and
   the numbers of a type are in range. Eighteen laws, in a record of
   their own ([range_laws]), say where the predicates hold and what the
   first gives; they are the laws of an invariant of the walk, for the
   [Let] of a simple, for a return, for a [Let] whose variable gets
   a type that one of eight creators makes, for the sets that the
   two provers of the tagged immediates answer, and for the types of
   the [Let]s of [%untag_imm] and of [%tag_imm]. No slice has them, and
   no law of the slices reads the predicates. A SECOND RECORD
   ([second_range_laws]) has the first and eight laws more, for a
   continuation and its uses: the three calls that answer the
   environment unchanged, the extension with no equation, the type
   that a binder gives for a value, the meet, what is found for a
   name, and the join of one use
   ([law_range_join_one_use_no_domain]). The parameters that are
   defined together, the parameters that get the types of their
   binders, and the types found for parameters need no law of their
   own ([parameters_defined_in_range],
   [parameters_with_unknown_types_in_range],
   [found_for_parameters_in_range]). The statement of the range for
   the join of one use in its domain ([law_range_join_one_use]), which
   has the premises of the laws of the values of the join, follows
   from the record ([range_join_one_use_holds]). THE LAWS OF THE RANGE
   ARE LAWS OF BOUNDS on the integers of the model: they do not give
   the form of a number of the compiler (the comment of
   [range_meaning]).

   THE NAMES. The laws take the model's variables, symbols, simples and
   constants (terms/), and the model's values, valuations and static
   environments (semantics/). The type [name] is taken from the model's
   grammar of types for this draft; it belongs with the identifiers. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaArity
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
Import ListNotations.

Module Contract.

(* ======================================================================== *)
(* The answers                                                              *)
(* ======================================================================== *)

(* [Or_bottom.t]. *)
Inductive or_bottom (A : Type) : Type :=
  | Bottom
  | Ok (a : A).
Arguments Bottom {A}.
Arguments Ok {A} a.

(* [proof_of_property] (flambda2_types.mli, line 714). *)
Inductive proof (A : Type) : Type :=
  | Proved (a : A)
  | Unknown.
Arguments Proved {A} a.
Arguments Unknown {A}.

(* [meet_shortcut] (flambda2_types.mli, line 709). *)
Inductive shortcut (A : Type) : Type :=
  | Known_result (a : A)
  | Need_meet
  | Invalid.
Arguments Known_result {A} a.
Arguments Need_meet {A}.
Arguments Invalid {A}.

(* [Target_system.Machine_width.t] (utils/target_system.mli, line 48). *)
Inductive width : Type :=
  | Width_thirty_two
  | Width_thirty_two_no_gc_tag_bit
  | Width_sixty_four.

(* ======================================================================== *)
(* The functions, as relations                                              *)
(* ======================================================================== *)

(* Each field has the name of the function of flambda2_types.mli and, in
   its comment, the line of its declaration there. A field relates the
   arguments to an answer. *)
Record functions : Type := {
  ty : Type;                                                       (* 20 *)
  tenv : Type;                                                     (* 38 *)

  (* The creators (lines 401 to 679). *)
  unknown : flambda_kind -> ty -> Prop;                           (* 405 *)
  (* the width, the kind, then what a binder states besides *)
  unknown_with_subkind :
    width -> flambda_kind -> param_subkind -> ty -> Prop;         (* 407 *)
  bottom : flambda_kind -> ty -> Prop;                            (* 402 *)
  alias_type_of : flambda_kind -> simple -> ty -> Prop;           (* 679 *)
  this_tagged_immediate : Z -> ty -> Prop;                        (* 461 *)
  any_tagged_immediate : ty -> Prop;                              (* 421 *)
  these_tagged_immediates : list Z -> ty -> Prop;                 (* 487 *)
  these_naked_immediates : list Z -> ty -> Prop;                  (* 532 *)

  kind : ty -> flambda_kind -> Prop;                              (* 682 *)
  arity_of_list : list ty -> arity -> Prop;                        (* 26 *)

  (* The typing environment (lines 119 to 296; at the tip of the branch
     of the fixes, which has no [notify_test_observer], lines 119 to
     281). *)
  create : tenv -> Prop;                                          (* 167 *)
  (* [create], with the width that it is given named *)
  create_at : width -> tenv -> Prop;                              (* 167 *)
  machine_width : tenv -> width -> Prop;                          (* 179 *)
  (* [add_definition] of a variable, at the normal name mode *)
  add_variable : tenv -> variable -> flambda_kind -> tenv -> Prop;  (* 192 *)
  add_symbol_definition : tenv -> symbol -> tenv -> Prop;         (* 196 *)
  add_equation : tenv -> name -> ty -> tenv -> Prop;              (* 204 *)
  (* the name of the result, then the scrutinee *)
  add_is_int_relation : tenv -> name -> simple -> tenv -> Prop;   (* 211 *)
  add_get_tag_relation : tenv -> name -> simple -> tenv -> Prop;  (* 213 *)
  (* [mem] with no name mode asked *)
  mem : tenv -> name -> bool -> Prop;                             (* 215 *)
  find : tenv -> name -> option flambda_kind -> ty -> Prop;       (* 219 *)
  (* [type_simple_in_term_exn], at the normal name mode *)
  type_simple_in_term : tenv -> simple -> ty * simple -> Prop;    (* 239 *)

  meet : tenv -> ty -> ty -> or_bottom (ty * tenv) -> Prop;       (* 298 *)

  (* One prover and one meet shortcut (lines 709 to 940). *)
  prove_equals_tagged_immediates :
    tenv -> ty -> proof (list Z) -> Prop;                         (* 719 *)
  meet_equals_tagged_immediates :
    tenv -> ty -> shortcut (list Z) -> Prop;                      (* 722 *)

  (* The join at a join point (lines 303 to 350). *)
  (* [Apply_cont_rewrite_id.t]: the identifier of a use *)
  use_id : Type;
  (* what the call of the join takes besides the environments *)
  join_context : Type;
  analysis : Type;                                                (* 303 *)
  (* the fork, the context, then the uses *)
  cut_and_n_way_join :
    tenv -> join_context -> list (tenv * use_id) ->
    tenv * option analysis -> Prop;                               (* 343 *)
  (* [fold_variables_created_at_join] with, inside it,
     [Simples_at_join.fold_definitions_at_uses] *)
  created_at_join :
    analysis -> list (name * flambda_kind * list (use_id * simple)) ->
    Prop;                                                    (* 336, 327 *)
  (* a test of the analysis that a call answered; not in the mli *)
  kept_defined_at_uses :
    tenv -> join_context -> list (tenv * use_id) -> analysis -> bool ->
    Prop;

  (* More of the typing environment, for the calls about a join. *)
  increment_scope : tenv -> tenv -> Prop;                         (* 190 *)
  (* the parameters, each with its kind *)
  add_definitions_of_params :
    tenv -> list (variable * flambda_kind) -> tenv -> Prop;       (* 194 *)
  find_params :
    tenv -> list (variable * flambda_kind) -> list ty -> Prop;    (* 221 *)
  (* the equations of the extension, each a name with a type;
     [Typing_env_extension.empty] (line 72) is the list with no
     equation, and has no field *)
  add_env_extension : tenv -> list (name * ty) -> tenv -> Prop;   (* 223 *)
  (* [get_canonical_simple_exn] with [~min_name_mode:Name_mode.normal]
     and with the optional argument [name_mode_of_existing_simple] not
     given; [None] is the exception [Not_found]. A call that gives that
     argument is not this field, and the laws of this field are not laws
     of it: at the normal mode it may answer a canonical variable that
     exists only in types. Simplify gives the argument only where it
     shares common subexpressions (simplify/simplify_primitive.ml,
     lines 31 to 32, and simplify/common_subexpression_elimination.ml). *)
  get_canonical_simple : tenv -> simple -> option simple -> Prop; (* 231 *)
  this_naked_immediate : Z -> ty -> Prop;                         (* 506 *)
  (* [Scope.t] *)
  scope : Type;
  current_scope : tenv -> scope -> Prop;                          (* 188 *)
  bump_current_level_scope : tenv -> tenv -> Prop;                (* 259 *)
  (* [Code_age_relation.t] *)
  code_ages : Type;
  code_age_relation : tenv -> code_ages -> Prop;                  (* 250 *)
  with_code_age_relation : tenv -> code_ages -> tenv -> Prop;     (* 252 *)
  (* the variable that holds the number, as a naked immediate *)
  tagged_immediate_alias_to : variable -> ty -> Prop;             (* 595 *)
  (* the environment, the type, then the shape *)
  meet_shape : tenv -> ty -> ty -> or_bottom tenv -> Prop;        (* 300 *)
  (* the type of the number, then the type of the tagged immediate *)
  tag_immediate : ty -> ty -> Prop                                (* 597 *)
}.

(* ======================================================================== *)
(* An implementation, and its graph                                         *)
(* ======================================================================== *)

(* What a call is, and what it is for a call to return an answer. For
   the port of the compiler a call is a computation of the port's monad,
   and it returns [a] if some run of it, from some state and with some
   fuel, ends with [a]. For the model a call is an optional answer. *)
Record calls : Type := {
  call : Type -> Type;
  returns : forall A : Type, call A -> A -> Prop
}.
Arguments returns c {A} _ _.

(* The functions as they are called. *)
Record implementation (C : calls) : Type := {
  i_ty : Type;
  i_tenv : Type;
  i_unknown : flambda_kind -> call C i_ty;
  i_unknown_with_subkind :
    width -> flambda_kind -> param_subkind -> call C i_ty;
  i_bottom : flambda_kind -> call C i_ty;
  i_alias_type_of : flambda_kind -> simple -> call C i_ty;
  i_this_tagged_immediate : Z -> call C i_ty;
  i_any_tagged_immediate : call C i_ty;
  i_these_tagged_immediates : list Z -> call C i_ty;
  i_these_naked_immediates : list Z -> call C i_ty;
  i_kind : i_ty -> call C flambda_kind;
  i_arity_of_list : list i_ty -> call C arity;
  i_create : call C i_tenv;
  i_create_at : width -> call C i_tenv;
  i_machine_width : i_tenv -> call C width;
  i_add_variable : i_tenv -> variable -> flambda_kind -> call C i_tenv;
  i_add_symbol_definition : i_tenv -> symbol -> call C i_tenv;
  i_add_equation : i_tenv -> name -> i_ty -> call C i_tenv;
  i_add_is_int_relation : i_tenv -> name -> simple -> call C i_tenv;
  i_add_get_tag_relation : i_tenv -> name -> simple -> call C i_tenv;
  i_mem : i_tenv -> name -> call C bool;
  i_find : i_tenv -> name -> option flambda_kind -> call C i_ty;
  i_type_simple_in_term : i_tenv -> simple -> call C (i_ty * simple);
  i_meet : i_tenv -> i_ty -> i_ty -> call C (or_bottom (i_ty * i_tenv));
  i_prove_equals_tagged_immediates :
    i_tenv -> i_ty -> call C (proof (list Z));
  i_meet_equals_tagged_immediates :
    i_tenv -> i_ty -> call C (shortcut (list Z));
  i_use_id : Type;
  i_join_context : Type;
  i_analysis : Type;
  i_cut_and_n_way_join :
    i_tenv -> i_join_context -> list (i_tenv * i_use_id) ->
    call C (i_tenv * option i_analysis);
  i_created_at_join :
    i_analysis ->
    call C (list (name * flambda_kind * list (i_use_id * simple)));
  i_kept_defined_at_uses :
    i_tenv -> i_join_context -> list (i_tenv * i_use_id) -> i_analysis ->
    call C bool;
  i_increment_scope : i_tenv -> call C i_tenv;
  i_add_definitions_of_params :
    i_tenv -> list (variable * flambda_kind) -> call C i_tenv;
  i_find_params :
    i_tenv -> list (variable * flambda_kind) -> call C (list i_ty);
  i_add_env_extension : i_tenv -> list (name * i_ty) -> call C i_tenv;
  i_get_canonical_simple : i_tenv -> simple -> call C (option simple);
  i_this_naked_immediate : Z -> call C i_ty;
  i_scope : Type;
  i_current_scope : i_tenv -> call C i_scope;
  i_bump_current_level_scope : i_tenv -> call C i_tenv;
  i_code_ages : Type;
  i_code_age_relation : i_tenv -> call C i_code_ages;
  i_with_code_age_relation : i_tenv -> i_code_ages -> call C i_tenv;
  i_tagged_immediate_alias_to : variable -> call C i_ty;
  i_meet_shape : i_tenv -> i_ty -> i_ty -> call C (or_bottom i_tenv);
  i_tag_immediate : i_ty -> call C i_ty
}.

(* The graph of an implementation: each relation holds of exactly the
   answers that the call returns. *)
Definition graph {C : calls} (I : implementation C) : functions :=
  {| ty := i_ty C I;
     tenv := i_tenv C I;
     unknown := fun k t => returns C (i_unknown C I k) t;
     unknown_with_subkind :=
       fun w k ps t => returns C (i_unknown_with_subkind C I w k ps) t;
     bottom := fun k t => returns C (i_bottom C I k) t;
     alias_type_of := fun k s t => returns C (i_alias_type_of C I k s) t;
     this_tagged_immediate :=
       fun i t => returns C (i_this_tagged_immediate C I i) t;
     any_tagged_immediate :=
       fun t => returns C (i_any_tagged_immediate C I) t;
     these_tagged_immediates :=
       fun imms t => returns C (i_these_tagged_immediates C I imms) t;
     these_naked_immediates :=
       fun imms t => returns C (i_these_naked_immediates C I imms) t;
     kind := fun t k => returns C (i_kind C I t) k;
     arity_of_list := fun ts a => returns C (i_arity_of_list C I ts) a;
     create := fun te => returns C (i_create C I) te;
     create_at := fun w te => returns C (i_create_at C I w) te;
     machine_width := fun te w => returns C (i_machine_width C I te) w;
     add_variable :=
       fun te x k te' => returns C (i_add_variable C I te x k) te';
     add_symbol_definition :=
       fun te sym te' =>
         returns C (i_add_symbol_definition C I te sym) te';
     add_equation :=
       fun te n t te' => returns C (i_add_equation C I te n t) te';
     add_is_int_relation :=
       fun te n s te' => returns C (i_add_is_int_relation C I te n s) te';
     add_get_tag_relation :=
       fun te n s te' => returns C (i_add_get_tag_relation C I te n s) te';
     mem := fun te n b => returns C (i_mem C I te n) b;
     find := fun te n k t => returns C (i_find C I te n k) t;
     type_simple_in_term :=
       fun te s r => returns C (i_type_simple_in_term C I te s) r;
     meet := fun te t1 t2 r => returns C (i_meet C I te t1 t2) r;
     prove_equals_tagged_immediates :=
       fun te t r =>
         returns C (i_prove_equals_tagged_immediates C I te t) r;
     meet_equals_tagged_immediates :=
       fun te t r =>
         returns C (i_meet_equals_tagged_immediates C I te t) r;
     use_id := i_use_id C I;
     join_context := i_join_context C I;
     analysis := i_analysis C I;
     cut_and_n_way_join :=
       fun fork context uses r =>
         returns C (i_cut_and_n_way_join C I fork context uses) r;
     created_at_join :=
       fun a created => returns C (i_created_at_join C I a) created;
     kept_defined_at_uses :=
       fun fork context uses a b =>
         returns C (i_kept_defined_at_uses C I fork context uses a) b;
     increment_scope :=
       fun te te' => returns C (i_increment_scope C I te) te';
     add_definitions_of_params :=
       fun te params te' =>
         returns C (i_add_definitions_of_params C I te params) te';
     find_params :=
       fun te params ts => returns C (i_find_params C I te params) ts;
     add_env_extension :=
       fun te equations te' =>
         returns C (i_add_env_extension C I te equations) te';
     get_canonical_simple :=
       fun te s canonical =>
         returns C (i_get_canonical_simple C I te s) canonical;
     this_naked_immediate :=
       fun i t => returns C (i_this_naked_immediate C I i) t;
     scope := i_scope C I;
     current_scope := fun te sc => returns C (i_current_scope C I te) sc;
     bump_current_level_scope :=
       fun te te' => returns C (i_bump_current_level_scope C I te) te';
     code_ages := i_code_ages C I;
     code_age_relation :=
       fun te ages => returns C (i_code_age_relation C I te) ages;
     with_code_age_relation :=
       fun te ages te' =>
         returns C (i_with_code_age_relation C I te ages) te';
     tagged_immediate_alias_to :=
       fun u t => returns C (i_tagged_immediate_alias_to C I u) t;
     meet_shape :=
       fun te t shape r => returns C (i_meet_shape C I te t shape) r;
     tag_immediate :=
       fun t tagged => returns C (i_tag_immediate C I t) tagged |}.

(* ======================================================================== *)
(* The meaning                                                              *)
(* ======================================================================== *)

Record meaning (F : functions) : Type := {
  (* The value has the type, under a static environment and a valuation
     of the variables. *)
  has_type : static_env -> env -> value -> ty F -> Prop;
  (* The valuation is one that the environment admits. FOR THE
     COMPILER, by a reading (not proved;
     tmp/PLAN/rearr/types-contract/marked-env-laws-1/
     MARKED-ENV-LAWS-1.md, section 3): AN ENVIRONMENT THAT IS MARKED
     BOTTOM ADMITS NO VALUATION. A look-up in it answers the bottom
     type for each name of its map (types/env/typing_env.ml, lines 469
     to 472), and [law_find] says that what is found is true of the
     value of the name. So a law that concludes that an answer admits
     a valuation says that its call does not mark the environment
     there. *)
  admits : static_env -> env -> tenv F -> Prop;
  (* The valuation respects the relations that the type names. *)
  respected : static_env -> env -> ty F -> Prop;
  (* The valuation is admitted before anything is defined: the names
     that the library has from the start have values of their kinds and
     of their types. *)
  starts : static_env -> env -> Prop;
  (* The library has the name from the start. *)
  imported : name -> Prop;
  (* The static environment gives each name of another unit a value of
     the type that the library has for it. *)
  agree : static_env -> Prop;
  (* The invariant of an environment that the witness keeps. FOR THE
     COMPILER, by a reading (not proved;
     tmp/PLAN/rearr/types-contract/keeps-fits-resolver-1/
     KEEPS-FITS-RESOLVER-1.md, section 2, and
     tmp/PLAN/rearr/types-contract/fits-width-1/FITS-WIDTH-1.md): six
     conditions of the map, the aliases and the levels of the
     environment, AND THE WIDTH: the environment was made at the width
     of the witness. The compiler's [create] may be called at another
     width; the environment that it answers then does not have the
     invariant, and no law says that it has. THE FOURTH OF THE SIX IS
     WHOLE: a canonical element is earlier than each of its aliases,
     two variables of one other unit not left out. An alias of two
     such variables breaks it (the comment of
     [law_add_equation_keeps]). AN EIGHTH CONDITION: NO
     TYPE THAT THE MAP STORES IS THE BOTTOM TYPE.
     [law_passed_over_made] needs it: where the type stored for the
     canonical name is the bottom type, the equation of an alias marks
     the environment and makes no alias (types/env/meet_env.ml, lines
     141 to 144). With the n-way join no call stores a bottom type
     (tmp/PLAN/rearr/types-contract/marked-env-laws-1/
     MARKED-ENV-LAWS-1.md, section 1). No condition reads the mark: an
     environment that is marked bottom may have the invariant. *)
  fits : tenv F -> Prop;
  (* What is asked of a type that the library is given in an
     environment. *)
  type_fits : tenv F -> ty F -> Prop;
  (* The environment has the name, at any name mode. *)
  knows : tenv F -> name -> Prop;
  (* The environment has the name at this kind. FOR THE COMPILER: the
     type that a look-up WITH NO KIND ASKED answers for the name is of
     the kind. It is not "a look-up at the kind returns". For a name
     whose type the resolver answers, a look-up returns at every kind
     asked (types/env/typing_env.ml, lines 465 to 468); for a name that
     the map holds, it stops at another kind (lines 469 to 471). So,
     read as a look-up that returns, a name of another unit would have
     every kind before an equation is written for it and one kind
     after, and no law that keeps the kinds would hold. *)
  kind_in : tenv F -> name -> flambda_kind -> Prop;
  (* The variable may occur in a term simplified under the
     environment. *)
  in_terms : tenv F -> variable -> Prop;
  (* The environment stores the variable: it is in its map of names to
     types. *)
  stores : tenv F -> variable -> Prop;
  (* The environment holds the two simples equal. *)
  holds_equal : tenv F -> simple -> simple -> Prop;
  (* The environment passes the variable over: it does not answer the
     variable for a simple of a term. *)
  passed_over : tenv F -> variable -> Prop;
  (* The environment is plain; the type is plain; the type is mild. A
     meet of a plain type with a mild type in a plain environment
     brings in no variable. *)
  plain_env : tenv F -> Prop;
  plain : ty F -> Prop;
  mild : ty F -> Prop;
  (* The library was given a resolver that answers no type for a name
     of another unit. *)
  resolves_nothing : Prop;
  (* What is asked of the fork, the context of a join and one of its
     uses, besides the invariant of the fork and of the use. *)
  joinable : tenv F -> join_context F -> tenv F -> Prop;
  (* The machine width of the target that the witness is of. *)
  target_width : width
}.

Arguments has_type {F} m statics valuation v t.
Arguments admits {F} m statics valuation te.
Arguments respected {F} m statics valuation t.
Arguments starts {F} m statics valuation.
Arguments imported {F} m n.
Arguments agree {F} m statics.
Arguments fits {F} m te.
Arguments type_fits {F} m te t.
Arguments knows {F} m te n.
Arguments kind_in {F} m te n k.
Arguments in_terms {F} m te x.
Arguments stores {F} m te x.
Arguments holds_equal {F} m te s1 s2.
Arguments passed_over {F} m te x.
Arguments plain_env {F} m te.
Arguments plain {F} m t.
Arguments mild {F} m t.
Arguments resolves_nothing {F} m.
Arguments joinable {F} m fork context use.
Arguments target_width {F} m.

(* The value of a name under a valuation. *)
Definition value_of (valuation : env) (n : name) : option value :=
  eval_simple valuation (simple_of_name n).

(* The second valuation gives every variable that the environment has the
   value, or no value, that the first gives it. *)
Definition extended {F : functions} (M : meaning F) (te : tenv F)
    (valuation valuation' : env) : Prop :=
  forall x : variable,
    knows M te (Name_var x) ->
    lookup x valuation' = lookup x valuation.

(* The environment has the simple at this kind. *)
Definition simple_at_kind {F : functions} (M : meaning F) (te : tenv F)
    (s : simple) (k : flambda_kind) : Prop :=
  match s with
  | Const c => kind_of_const c = k
  | Var x => knows M te (Name_var x) /\ kind_in M te (Name_var x) k
  | Symbol sym =>
    knows M te (Name_symbol sym) /\ kind_in M te (Name_symbol sym) k
  end.

(* The environment has the simple, if the simple is a name. *)
Definition knows_simple {F : functions} (M : meaning F) (te : tenv F)
    (s : simple) : Prop :=
  match s with
  | Const _ => True
  | Var x => knows M te (Name_var x)
  | Symbol sym => knows M te (Name_symbol sym)
  end.

(* A type that the library may be given in the environment, with a
   valuation that respects its relations. *)
Definition usable {F : functions} (M : meaning F) (statics : static_env)
    (valuation : env) (te : tenv F) (t : ty F) : Prop :=
  type_fits M te t /\ respected M statics valuation t.

(* A tag of a block that a [Get_tag] relation may name (decision D23 of
   the model: from 0 to 255). *)
Definition tag_in_range (tag : Z) : Prop := (0 <= tag <= 255)%Z.

(* The value is a tagged immediate whose number is in the list. *)
Definition tagged_immediate_in (imms : list Z) (v : value) : Prop :=
  exists i : Z, v = Value_const (Tagged_immediate i) /\ In i imms.

Definition is_tagged_immediate (v : value) : Prop :=
  exists i : Z, v = Value_const (Tagged_immediate i).

(* The value is a naked immediate whose number is in the list. *)
Definition naked_immediate_in (imms : list Z) (v : value) : Prop :=
  exists i : Z, v = Value_const (Naked_immediate i) /\ In i imms.

(* The value is the tagged immediate of the number that the valuation
   gives the variable as a naked immediate. *)
Definition tagged_immediate_of (valuation : env) (u : variable) (v : value)
    : Prop :=
  exists i : Z,
    v = Value_const (Tagged_immediate i)
    /\ lookup u valuation = Some (Value_const (Naked_immediate i)).

(* ======================================================================== *)
(* The laws                                                                 *)
(* ======================================================================== *)

Section Laws.

Variable F : functions.
Variable M : meaning F.

(* ----- The start. ------------------------------------------------------- *)

(* At the start of a unit, under a static environment that agrees with
   what the library has of other units, the empty valuation is admitted.
   This is what makes [admits] hold of something. *)
Definition law_start : Prop :=
  forall statics : static_env,
    statics_valid statics -> agree M statics -> starts M statics [].

(* Where the library was given a resolver that answers no type for a
   name of another unit, every static environment agrees with what the
   library has of other units. For the compiler, by a reading
   (tmp/PLAN/rearr/types-contract/frame-three-items-1/
   FRAME-THREE-ITEMS-1.md, section 2; not proved): the library then
   has, for a symbol of another unit, the type of a value that is not
   null of which nothing else is known, and for a variable the unknown
   type of its kind (types/env/typing_env.ml, lines 380 to 381 and 436
   to 455). The empty valuation gives no variable a value, and it
   gives a symbol a value that is of the kind [Value] and is not null,
   whatever the static environment is. FOR THE MODEL [agree] IS
   [True]: the model has no other unit, and its witness is no
   evidence for this law. *)
Definition law_agree_quiet : Prop :=
  resolves_nothing M -> forall statics : static_env, agree M statics.

(* A valuation is admitted only under a valid static environment. So
   the premise [statics_valid] of a law that has [admits] among its
   premises asks nothing more. *)
Definition law_admits_valid_statics : Prop :=
  forall (te : tenv F) (statics : static_env) (valuation : env),
    admits M statics valuation te -> statics_valid statics.

(* The value, if it is a block or a symbol that holds a block, has a
   tag that a relation may name. *)
Definition in_range (statics : static_env) (v : value) : Prop :=
  forall (tag : Z) (fields : list value),
    block_of statics v = Some (tag, fields) -> tag_in_range tag.

(* Every variable that the environment stores holds a value, and every
   block that a symbol holds, or a variable that the environment
   stores, has a tag that a relation may name. *)
Definition valued (statics : static_env) (valuation : env) (te : tenv F)
    : Prop :=
  (forall x : variable,
     stores M te x -> exists v : value, lookup x valuation = Some v)
  /\ forall (s : simple) (w : value) (tag : Z) (fields : list value),
       (forall x : variable, s = Var x -> stores M te x) ->
       eval_simple valuation s = Some w ->
       block_of statics w = Some (tag, fields) ->
       tag_in_range tag.

(* A variable that the environment stores is one that it has. *)
Definition law_stored_known : Prop :=
  forall (te : tenv F) (x : variable),
    stores M te x -> knows M te (Name_var x).

(* A variable that may occur in terms is one that the environment
   stores. For the compiler: a variable that the map does not have has
   no name mode, or the name mode of the types only
   (types/env/typing_env.ml, lines 525 to 547). So a valuation that is
   valued gives a value to every variable that may occur in terms. *)
Definition law_in_terms_stored : Prop :=
  forall (te : tenv F) (x : variable), in_terms M te x -> stores M te x.

(* An environment admits a valuation that gives each variable that the
   environment has the value that an admitted valuation gives it. So
   the environment at a fork admits the valuation at a use, which gives
   values to more variables. *)
Definition law_admits_extended : Prop :=
  forall (te : tenv F) (statics : static_env) (valuation valuation' : env),
    fits M te ->
    admits M statics valuation te ->
    extended M te valuation valuation' ->
    admits M statics valuation' te.

(* [create] returns, and [unknown] returns at each kind. *)
Definition law_create_returns : Prop := exists te : tenv F, create F te.

Definition law_unknown_returns : Prop :=
  forall k : flambda_kind, exists t : ty F, unknown F k t.

(* [kind] returns for every type. Simplify defines a variable at the
   kind that [kind] answers for the type that it then gives the
   variable (simplify/env/downwards_env.ml, lines 422 to 426). *)
Definition law_kind_returns : Prop :=
  forall t : ty F, exists k : flambda_kind, kind F t k.

(* [machine_width] returns for every environment. Simplify reads the
   width in the typing environment where it walks a [Switch]
   (simplify/simplify_switch_expr.ml, lines 316 and 773) and where it
   records a use (simplify/env/continuation_uses_env.ml, line 78). The
   compiler's function reads a field (types/env/typing_env.ml, line
   362). *)
Definition law_machine_width_returns : Prop :=
  forall te : tenv F, exists w : width, machine_width F te w.

(* [create_at] is [create] with its width named. What it answers at
   the width of the witness, [create] answers; and [machine_width]
   answers the width named for what it answers. THE FIRST LAW HAS THE
   PREMISE THAT THE WIDTH IS THE WIDTH OF THE WITNESS: the compiler's
   [create] answers at every width (types/env/typing_env.ml, lines 346
   to 360), and a witness is of one. With no premise the law, with
   [law_create] and [law_machine_width], would give that [create_at]
   answers at one width only, which is false of the compiler. The
   compiler's [create] writes the width in the field that
   [machine_width] reads (lines 346 to 347 and 362). Simplify gives
   one width to the first typing environment and to its own
   environment of the way down (simplify/simplify.ml, lines 27 and 34
   to 35; simplify/env/downwards_env.ml, lines 240 to 247): that is a
   fact of the client, and a client that starts with [create_at] takes
   it as a premise. No law says that [create_at] returns. *)
Definition law_create_at : Prop :=
  forall (w : width) (te : tenv F),
    create_at F w te -> w = target_width M -> create F te.

Definition law_create_at_width : Prop :=
  forall (w : width) (te : tenv F),
    create_at F w te -> machine_width F te w.

(* The first environment has the invariant, admits the valuations of the
   start, and has the imported names only. *)
Definition law_create : Prop :=
  forall te : tenv F,
    create F te ->
    fits M te
    /\ (forall (statics : static_env) (valuation : env),
          starts M statics valuation -> admits M statics valuation te)
    /\ forall n : name, knows M te n -> imported M n.

(* The first environment stores no variable. *)
Definition law_create_no_variable : Prop :=
  forall (te : tenv F) (x : variable), create F te -> ~ stores M te x.

(* ----- The creators: which values the type made holds. ------------------ *)

(* An unknown type holds every value of its kind, and no other. *)
Definition law_unknown : Prop :=
  forall (k : flambda_kind) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    unknown F k t ->
    (has_type M statics valuation v t <-> kind_of_value v = k).

(* A bottom type holds no value. *)
Definition law_bottom : Prop :=
  forall (k : flambda_kind) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    bottom F k t -> ~ has_type M statics valuation v t.

(* An alias type holds the value of its simple, if that value is of the
   kind, and no other value. *)
Definition law_alias_type_of : Prop :=
  forall (k : flambda_kind) (s : simple) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    alias_type_of F k s t ->
    (has_type M statics valuation v t
     <-> eval_simple valuation s = Some v /\ kind_of_value v = k).

(* The type of one tagged immediate holds that constant, and no other
   value. *)
Definition law_this_tagged_immediate : Prop :=
  forall (i : Z) (t : ty F) (statics : static_env) (valuation : env)
    (v : value),
    this_tagged_immediate F i t ->
    (has_type M statics valuation v t
     <-> v = Value_const (Tagged_immediate i)).

(* The type of a set of tagged immediates holds the tagged immediates
   whose number is in the set, and no other value. *)
Definition law_these_tagged_immediates : Prop :=
  forall (imms : list Z) (t : ty F) (statics : static_env) (valuation : env)
    (v : value),
    these_tagged_immediates F imms t ->
    (has_type M statics valuation v t <-> tagged_immediate_in imms v).

(* The type of any tagged immediate holds every tagged immediate, and no
   other value. *)
Definition law_any_tagged_immediate : Prop :=
  forall (t : ty F) (statics : static_env) (valuation : env) (v : value),
    any_tagged_immediate F t ->
    (has_type M statics valuation v t <-> is_tagged_immediate v).

(* The type of a set of naked immediates holds the naked immediates
   whose number is in the set, and no other value. *)
Definition law_these_naked_immediates : Prop :=
  forall (imms : list Z) (t : ty F) (statics : static_env) (valuation : env)
    (v : value),
    these_naked_immediates F imms t ->
    (has_type M statics valuation v t <-> naked_immediate_in imms v).

(* The type that [tagged_immediate_alias_to] makes for a variable holds
   the tagged immediate of the number of the variable, and no other
   value. For the compiler (types/grammar/type_grammar.ml, lines 4709
   to 4728): a value that is not null, a variant with no block whose
   immediates are the alias type of the variable at the kind of the
   naked immediates. *)
Definition law_tagged_immediate_alias_to : Prop :=
  forall (u : variable) (t : ty F) (statics : static_env) (valuation : env)
    (v : value),
    tagged_immediate_alias_to F u t ->
    (has_type M statics valuation v t <-> tagged_immediate_of valuation u v).

(* The type that [tag_immediate] makes of a type holds the tagged
   immediate of each number whose naked immediate has that type, and
   no other value. For the compiler (types/grammar/type_grammar.ml,
   lines 4709 to 4724): a value that is not null, a variant with no
   block whose immediates are the type given. For a type that is not
   of the kind of the naked immediates the compiler's function stops
   the run, and so answers nothing. *)
Definition law_tag_immediate : Prop :=
  forall (t tagged : ty F) (statics : static_env) (valuation : env)
    (v : value),
    tag_immediate F t tagged ->
    (has_type M statics valuation v tagged
     <-> exists i : Z,
           v = Value_const (Tagged_immediate i)
           /\ has_type M statics valuation
                (Value_const (Naked_immediate i)) t).

(* The type that a binder gives, at the width of the witness, holds
   every value of the kind that is of what the binder states. A binder
   states something only of a value of the kind [Value]. *)
(* CR-someday mshinwell: The subkinds are the model's
   (terms/FlambdaKind.v), which has no subkind for an array or for a
   block of floats, and which keeps only the tag of a constructor whose
   fields are not all values. For a binder that states one of these the
   law asks the type to hold more values than the compiler's binder
   states. *)
Definition law_unknown_with_subkind : Prop :=
  forall (k : flambda_kind) (ps : param_subkind) (t : ty F)
    (statics : static_env) (valuation : env) (v : value),
    unknown_with_subkind F (target_width M) k ps t ->
    kind_of_value v = k ->
    (k = Value -> value_at statics ps v = true) ->
    has_type M statics valuation v t.

(* ----- The creators: the type made may be given to the library. --------- *)

(* A type made by a creator may be given in every environment that has
   the invariant and, for an alias, has the simple at the kind. Every
   valuation respects it. *)
Definition law_creators_usable : Prop :=
  forall (te : tenv F) (statics : static_env) (valuation : env),
    fits M te ->
    (forall (k : flambda_kind) (t : ty F),
       unknown F k t -> usable M statics valuation te t)
    /\ (forall (k : flambda_kind) (t : ty F),
          bottom F k t -> usable M statics valuation te t)
    /\ (forall (i : Z) (t : ty F),
          this_tagged_immediate F i t -> usable M statics valuation te t)
    /\ (forall (k : flambda_kind) (s : simple) (t : ty F),
          alias_type_of F k s t ->
          simple_at_kind M te s k ->
          usable M statics valuation te t).

(* The same, of a type that a binder gives at the width of the witness,
   and of the types of immediates. *)
Definition law_more_creators_usable : Prop :=
  forall (te : tenv F) (statics : static_env) (valuation : env),
    fits M te ->
    (forall (k : flambda_kind) (ps : param_subkind) (t : ty F),
       unknown_with_subkind F (target_width M) k ps t ->
       usable M statics valuation te t)
    /\ (forall t : ty F,
          any_tagged_immediate F t -> usable M statics valuation te t)
    /\ (forall (imms : list Z) (t : ty F),
          these_tagged_immediates F imms t ->
          usable M statics valuation te t)
    /\ (forall (imms : list Z) (t : ty F),
          these_naked_immediates F imms t ->
          usable M statics valuation te t).

(* The type that [tagged_immediate_alias_to] makes may be given in
   every environment that has the invariant and has the variable at the
   kind of the naked immediates. Every valuation respects it. *)
Definition law_tagged_immediate_alias_to_usable : Prop :=
  forall (te : tenv F) (u : variable) (t : ty F) (statics : static_env)
    (valuation : env),
    fits M te ->
    simple_at_kind M te (Var u) (Naked_number Kind_naked_immediate) ->
    tagged_immediate_alias_to F u t ->
    usable M statics valuation te t.

(* The type that [tag_immediate] makes of a type of the kind of the
   naked immediates may be given where that type may be given, and a
   valuation that respects the one respects the other. *)
Definition law_tag_immediate_usable : Prop :=
  forall (te : tenv F) (t tagged : ty F) (statics : static_env)
    (valuation : env),
    fits M te ->
    kind F t (Naked_number Kind_naked_immediate) ->
    usable M statics valuation te t ->
    tag_immediate F t tagged ->
    usable M statics valuation te tagged.

(* ----- The kind. --------------------------------------------------------- *)

(* A value of a type has the kind of the type. *)
Definition law_kind : Prop :=
  forall (t : ty F) (k : flambda_kind) (statics : static_env)
    (valuation : env) (v : value),
    kind F t k ->
    has_type M statics valuation v t ->
    kind_of_value v = k.

(* A type has one kind. Simplify defines a variable at the kind that
   [kind] answers for its type. *)
Definition law_kind_determined : Prop :=
  forall (t : ty F) (k k' : flambda_kind),
    kind F t k -> kind F t k' -> k = k'.

(* The kind of a type made by a creator is the kind given. *)
Definition law_creators_kind : Prop :=
  forall (k k' : flambda_kind) (t : ty F),
    kind F t k' ->
    (unknown F k t -> k' = k)
    /\ (bottom F k t -> k' = k)
    /\ (forall s : simple, alias_type_of F k s t -> k' = k).

(* The kind of a type that a binder gives is the kind given, at every
   width. A type of tagged immediates is of the kind [Value], and a type
   of naked immediates is of the kind of the naked immediates. *)
Definition law_more_creators_kind : Prop :=
  forall (k' : flambda_kind) (t : ty F),
    kind F t k' ->
    (forall (w : width) (k : flambda_kind) (ps : param_subkind),
       unknown_with_subkind F w k ps t -> k' = k)
    /\ (forall i : Z, this_tagged_immediate F i t -> k' = Value)
    /\ (any_tagged_immediate F t -> k' = Value)
    /\ (forall imms : list Z,
          these_tagged_immediates F imms t -> k' = Value)
    /\ (forall imms : list Z,
          these_naked_immediates F imms t ->
          k' = Naked_number Kind_naked_immediate).

(* The type that [tagged_immediate_alias_to] makes is of the kind
   [Value]. *)
Definition law_tagged_immediate_alias_to_kind : Prop :=
  forall (u : variable) (t : ty F) (k : flambda_kind),
    tagged_immediate_alias_to F u t -> kind F t k -> k = Value.

(* The type that [tag_immediate] makes is of the kind [Value]. *)
Definition law_tag_immediate_kind : Prop :=
  forall (t tagged : ty F) (k : flambda_kind),
    tag_immediate F t tagged -> kind F tagged k -> k = Value.

(* The arity answered has one component for each type, in order: the
   kind of the type, and never an unboxed product. *)
Definition law_arity_of_list : Prop :=
  forall (ts : list (ty F)) (a : arity),
    arity_of_list F ts a ->
    exists kinds : list flambda_kind,
      Forall2 (kind F) ts kinds /\ a = arity_of_kinds kinds.

(* ----- The environment. -------------------------------------------------- *)

(* A new variable: the environment answered has the invariant, has the
   variable at the kind and every name that the first had at its kind,
   and admits the valuation with any value of the kind for the
   variable. *)
Definition law_add_variable : Prop :=
  forall (te te' : tenv F) (x : variable) (k : flambda_kind)
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te' ->
    fits M te'
    /\ knows M te' (Name_var x)
    /\ kind_in M te' (Name_var x) k
    /\ (forall n : name, knows M te n -> knows M te' n)
    /\ (forall (n : name) (k' : flambda_kind),
          kind_in M te n k' -> kind_in M te' n k')
    /\ (admits M statics valuation te ->
        kind_of_value v = k ->
        admits M statics ((x, v) :: valuation) te').

(* A symbol is defined: the environment answered has the invariant, has
   the symbol at the kind [Value] and every name that the first had at
   its kind, and admits every valuation that the first admits. *)
Definition law_add_symbol_definition : Prop :=
  forall (te te' : tenv F) (sym : symbol),
    fits M te ->
    add_symbol_definition F te sym te' ->
    fits M te'
    /\ knows M te' (Name_symbol sym)
    /\ kind_in M te' (Name_symbol sym) Value
    /\ (forall n : name, knows M te n -> knows M te' n)
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M te n k -> kind_in M te' n k)
    /\ forall (statics : static_env) (valuation : env),
         admits M statics valuation te -> admits M statics valuation te'.

(* After a new variable, the environment stores that variable and
   those that it stored before; after a symbol is defined, those that
   it stored before. *)
Definition law_add_variable_stores : Prop :=
  forall (te te' : tenv F) (x y : variable) (k : flambda_kind),
    add_variable F te x k te' ->
    (stores M te' y <-> y = x \/ stores M te y).

Definition law_add_symbol_definition_stores : Prop :=
  forall (te te' : tenv F) (sym : symbol) (x : variable),
    add_symbol_definition F te sym te' ->
    (stores M te' x <-> stores M te x).

(* [machine_width] answers the width of the witness, for an
   environment that has the invariant. For the compiler the invariant
   has it that the environment was made at that width (the comment at
   [fits]): the field that [machine_width] reads is written by
   [create] only, and every other environment is a copy that keeps it
   (types/env/typing_env.ml, lines 346 to 347 and 362;
   tmp/PLAN/rearr/types-contract/fits-width-1/FITS-WIDTH-1.md, a
   reading). An environment that [create_at] answers at another width
   is outside this law. *)
Definition law_machine_width : Prop :=
  forall (te : tenv F) (w : width),
    fits M te -> machine_width F te w -> w = target_width M.

(* [mem] answers whether the environment has the name. Simplify decides
   by it whether to define a name. *)
Definition law_mem : Prop :=
  forall (te : tenv F) (n : name) (b : bool),
    mem F te n b -> (b = true <-> knows M te n).

(* What is found for a name is true of the value of the name, and the
   valuation respects it. *)
Definition law_find : Prop :=
  forall (te : tenv F) (n : name) (k : option flambda_kind) (t : ty F)
    (statics : static_env) (valuation : env) (v : value),
    admits M statics valuation te ->
    find F te n k t ->
    (value_of valuation n = Some v -> has_type M statics valuation v t)
    /\ respected M statics valuation t.

(* What is found may be given to the library again. *)
Definition law_find_fits : Prop :=
  forall (te : tenv F) (n : name) (k : option flambda_kind) (t : ty F),
    fits M te -> find F te n k t -> type_fits M te t.

(* The type found, where a kind is asked for, is of that kind, and the
   environment has the name at that kind, where the resolver answers
   no type for a name of another unit. For the compiler, by a reading
   (tmp/PLAN/rearr/types-contract/resolver-laws-1/RESOLVER-LAWS-1.md,
   row 20; not proved): where the resolver answers an environment that
   has a type for the name, the look-up answers that type and does not
   compare its kind with the kind asked (types/env/typing_env.ml, lines
   465 to 468). Where it answers no type, a kind that does not match
   is a fatal error (lines 396 to 405, 440, 444 and 455), so no call
   returns. A CLIENT WITH A VARIABLE THAT IT DEFINED uses
   [law_find_kind_stored], below, and needs no premise on the
   resolver. *)
Definition law_find_kind : Prop :=
  resolves_nothing M ->
  forall (te : tenv F) (n : name) (k : flambda_kind) (t : ty F),
    find F te n (Some k) t -> kind F t k /\ kind_in M te n k.

(* The same for a variable that the environment stores, with no
   premise on the resolver. For the compiler, by a reading (not
   proved): for a name that the map holds, the look-up compares the
   kind of the type with the kind asked, and stops where they differ
   (types/env/typing_env.ml, lines 396 to 405 and 469 to 471); the
   resolver is not asked. A variable that a client defined may occur
   in terms ([law_add_variable_in_terms]), and so is stored
   ([law_in_terms_stored]). *)
Definition law_find_kind_stored : Prop :=
  forall (te : tenv F) (x : variable) (k : flambda_kind) (t : ty F),
    stores M te x ->
    find F te (Name_var x) (Some k) t ->
    kind F t k /\ kind_in M te (Name_var x) k.

(* The simple answered for a simple of a term has the value of the
   simple, and the type answered is true of that value. *)
Definition law_type_simple_in_term : Prop :=
  forall (te : tenv F) (s canonical : simple) (t : ty F)
    (statics : static_env) (valuation : env),
    admits M statics valuation te ->
    type_simple_in_term F te s (t, canonical) ->
    eval_simple valuation canonical = eval_simple valuation s
    /\ forall v : value,
         eval_simple valuation s = Some v ->
         has_type M statics valuation v t.

(* THE DOMAINS. The compiler's n-way meet joins, inside, the
   environments of two cases of a type that are both left. Such a join
   may give a variable that it brings in from one case an equation in
   an enclosing case, and the meet then drops a case that holds the
   value (overnight-8dec/stream-b/b3/CARRIED-ON-THE-COMPILER-1.md, a
   run). So each law of the values of a call that goes through the meet
   is stated in a DOMAIN: an equation, the meet, an extension and the
   join. In a domain a join inside the meet, where it runs, has nothing
   to join: no constraint of a case that is not empty is joined. Such a
   join runs in the meet of two types that may both be null
   (types/meet_and_n_way_join.ml, lines 350 to 356;
   overnight-8dec/stream-b/b3/DOMAIN-RUNS-1.md, a run). The forms with
   no domain have the names that end with [_unrestricted]. *)

(* What a binder states, where it states nothing of the value: a value
   of the subkind that states nothing, which may be null or may not; or
   a naked number. The part that is not null of the type that the
   compiler gives for the first is unknown, and the type that it gives
   for the second is the unknown type
   (types/grammar/more_type_creators.ml, lines 494 to 511 and 627 to
   632): a meet with such a type opens nothing of the other type
   (types/meet_and_n_way_join.ml, lines 1082 to 1088;
   overnight-8dec/stream-b/b3/MEET-WITH-THE-KINDS-HEAD-1.md and
   DOMAIN-RUNS-2.md, runs). *)
Definition states_nothing (k : flambda_kind) (ps : param_subkind) : Prop :=
  (k = Value /\ exists nullable : bool, ps = (nullable, Subkind_anything))
  \/ exists number : naked_number_kind, k = Naked_number number.

(* The type is one that a binder gives where it states nothing. *)
Definition binder_type_of_nothing (t : ty F) : Prop :=
  exists (w : width) (k : flambda_kind) (ps : param_subkind),
    states_nothing k ps /\ unknown_with_subkind F w k ps t.

(* The environment has given the variable no type since the variable
   was defined, at the kind. The environment is the answer of
   [add_variable] for it, on an environment that has the invariant and
   did not have the variable; or it is the answer, on an environment of
   which the same holds, of [add_variable] for another variable, or of
   an equation that gives another variable, to which the environment
   has itself given no type, the alias type of a simple that is not
   the variable. Simplify gives the variable of a [Let] its type in the
   first of these (simplify/env/downwards_env.ml, lines 422 to 426). It
   gives the parameters of a handler their types in the others, WHERE
   NO BINDER STATES A SUBKIND: it defines them all, and then gives each
   the type of its argument, an alias type (simplify/join_points.ml,
   lines 259 to 318; the equation is line 302). Each parameter is then
   without a type where its turn comes, which is what the third rule
   asks of the variable that gets the alias type. WHERE A BINDER
   STATES A SUBKIND, and a value that is not nullable is enough
   (kinds/flambda_kind.ml, lines 1245 to 1250), Simplify first meets
   the binder's type with the argument's type, and gives the parameter
   the type answered, or the bottom type (simplify/join_points.ml,
   lines 286 to 301). No rule here is of a meet, or of an equation of
   another type: after such a step the rules do not give [untyped] of
   the parameters whose turn comes later. A client pays those calls
   another way (the plain part of [equation_in_domain]).
   For the compiler, by a reading and a run
   (overnight-8dec/stream-b/b3/DOMAIN-RUNS-2.md; not proved): the
   variable has the unknown type (types/env/typing_env.ml, lines 670 to
   672) and no type names it, so an equation on it opens nothing of the
   type given. *)
Inductive untyped : tenv F -> variable -> flambda_kind -> Prop :=
  | Untyped_defined (before te : tenv F) (x : variable) (k : flambda_kind) :
    fits M before ->
    ~ knows M before (Name_var x) ->
    add_variable F before x k te ->
    untyped te x k
  | Untyped_variable (te te' : tenv F) (x y : variable)
      (k k' : flambda_kind) :
    untyped te x k ->
    y <> x ->
    add_variable F te y k' te' ->
    untyped te' x k
  | Untyped_alias (te te' : tenv F) (x y : variable) (k k' : flambda_kind)
      (a : simple) (t : ty F) :
    untyped te x k ->
    untyped te y k' ->
    y <> x ->
    a <> Var x ->
    alias_type_of F k' a t ->
    add_equation F te (Name_var y) t te' ->
    untyped te' x k.

(* THE DOMAIN OF AN EQUATION: the name is a variable that the
   environment has given no type, and the type is of the kind of its
   definition; or the environment is plain and the type is mild (the
   comment PLAIN AND MILD, before [law_plain_mild]). *)
Definition equation_in_domain (te : tenv F) (n : name) (t : ty F) : Prop :=
  (exists (x : variable) (k : flambda_kind),
     n = Name_var x /\ untyped te x k /\ kind F t k)
  \/ (plain_env M te /\ mild M t).

(* THE DOMAIN OF THE MEET: the environment is plain, one type is plain
   and the other is mild; or one of the two types is one that a binder
   gives where it states nothing. *)
Definition meet_in_domain (te : tenv F) (t1 t2 : ty F) : Prop :=
  (plain_env M te
   /\ ((plain M t1 /\ mild M t2) \/ (mild M t1 /\ plain M t2)))
  \/ binder_type_of_nothing t1
  \/ binder_type_of_nothing t2.

(* THE DOMAIN OF AN EXTENSION: it has no equation. *)
Definition extension_in_domain (equations : list (name * ty F)) : Prop :=
  equations = [].

(* An equation that is true of the value of the name is added, in the
   domain: a valuation that differs only on new variables is admitted.
   It is valued in the environment answered, if the first was valued in
   the first environment. *)
Definition law_add_equation : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    equation_in_domain te n t ->
    usable M statics valuation te t ->
    statics_valid statics ->
    admits M statics valuation te ->
    value_of valuation n = Some v ->
    has_type M statics valuation v t ->
    add_equation F te n t te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* The same with no domain. *)
Definition law_add_equation_unrestricted : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    usable M statics valuation te t ->
    statics_valid statics ->
    admits M statics valuation te ->
    value_of valuation n = Some v ->
    has_type M statics valuation v t ->
    add_equation F te n t te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* It keeps the invariant and the names. The type is of the kind at
   which the environment has the name.
   THIS STATEMENT IS NOT A LAW OF THE COMPILER'S LIBRARY WHERE TYPES OF
   ANOTHER UNIT ARE LOADED (B4's input, reached from a source). IT IS
   WHAT A CLIENT WITH A QUIET LOADER HAS. The law of the contract is
   [law_guarded_add_equation_keeps], below.
   THE INPUT THAT MAKES IT FALSE: the first environment, with a loader
   that answers the environment of another unit which holds two
   variables; an equation that gives one the alias type of the other.
   Neither variable is earlier than the other: each variable of an
   exported environment has one binding time
   (types/env/cached_level.ml, lines 96 to 100; types/env/aliases.ml,
   lines 385 to 430). The compiler makes the second canonical (lines
   698 to 704), and the answer breaks the fourth condition of [fits]:
   a canonical element is earlier than each of its aliases. With its
   heavy checks the compiler stops there, and has no answer (lines
   464 to 482, 691). B4 ran the call, and reached the stop from a
   source of two files (overnight-8dec/stream-b/b4/
   RUNS-FOR-B1-GROUP-1.md and HEAVY-CHECK-ALIAS-ONE-UNIT-B4-1.md); the
   reading is tmp/PLAN/rearr/types-contract/alias-of-two-imported-1/
   ALIAS-OF-TWO-IMPORTED-1.md. Where the loader answers no type for a
   name of another unit, an alias of two such variables is dropped
   (types/env/typing_env.ml, lines 884 to 893), and the invariant is
   kept. *)
Definition law_add_equation_keeps : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    fits M te'
    /\ (forall n' : name, knows M te n' -> knows M te' n')
    /\ forall (n' : name) (k' : flambda_kind),
         kind_in M te n' k' -> kind_in M te' n' k'.

(* THE LAW OF THE CONTRACT: the statement above, where the library was
   given a resolver that answers no type for a name of another unit.
   B4 ran the input that makes the statement false with another
   loader. *)
Definition law_guarded_add_equation_keeps : Prop :=
  resolves_nothing M -> law_add_equation_keeps.

(* ----- The relations. ---------------------------------------------------- *)

(* The two laws of the values of a relation have no domain: a relation
   is added through the meet, and a type that names a relation is not
   mild. They are laws of [unrestricted_slice]. *)

(* [Get_tag]: the environment has the name and the scrutinee, the name
   holds the tag of the scrutinee, and the scrutinee IS A BLOCK. The law
   does not admit a valuation in which the scrutinee is an immediate:
   the compiler's meet takes the scrutinee of such a relation to be a
   block. *)
Definition law_add_get_tag_relation : Prop :=
  forall (te te' : tenv F) (n : name) (scrutinee : simple)
    (statics : static_env) (valuation : env) (w : value) (tag : Z)
    (fields : list value),
    fits M te ->
    knows M te n ->
    knows_simple M te scrutinee ->
    statics_valid statics ->
    admits M statics valuation te ->
    eval_simple valuation scrutinee = Some w ->
    block_of statics w = Some (tag, fields) ->
    tag_in_range tag ->
    value_of valuation n = Some (Value_const (Naked_immediate tag)) ->
    add_get_tag_relation F te n scrutinee te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* [Is_int]: the environment has the name and the scrutinee, and the
   name holds 1 and the scrutinee is a tagged immediate, or the name
   holds 0 and the scrutinee is a block. *)
Definition law_add_is_int_relation : Prop :=
  forall (te te' : tenv F) (n : name) (scrutinee : simple)
    (statics : static_env) (valuation : env) (w : value) (answer : Z),
    fits M te ->
    knows M te n ->
    knows_simple M te scrutinee ->
    statics_valid statics ->
    admits M statics valuation te ->
    eval_simple valuation scrutinee = Some w ->
    ((exists i : Z, w = Value_const (Tagged_immediate i)) /\ answer = 1%Z)
    \/ ((exists (tag : Z) (fields : list value),
           block_of statics w = Some (tag, fields))
        /\ answer = 0%Z) ->
    value_of valuation n = Some (Value_const (Naked_immediate answer)) ->
    add_is_int_relation F te n scrutinee te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* A relation that is added keeps the invariant, the names and their
   kinds, where the environment has the name of the result as a naked
   immediate and the scrutinee as a value. *)
Definition relation_keeps
    (add_relation : tenv F -> name -> simple -> tenv F -> Prop) : Prop :=
  forall (te te' : tenv F) (n : name) (scrutinee : simple),
    fits M te ->
    knows M te n ->
    kind_in M te n (Naked_number Kind_naked_immediate) ->
    simple_at_kind M te scrutinee Value ->
    add_relation te n scrutinee te' ->
    fits M te'
    /\ (forall n' : name, knows M te n' -> knows M te' n')
    /\ forall (n' : name) (k' : flambda_kind),
         kind_in M te n' k' -> kind_in M te' n' k'.

(* The two statements of the relations.
   EACH IS NOT A LAW OF THE COMPILER'S LIBRARY WHERE TYPES OF
   ANOTHER UNIT ARE LOADED (B4's input, reached from a source). IT IS
   WHAT A CLIENT WITH A QUIET LOADER HAS. The law of the contract is
   [law_guarded_add_get_tag_relation_keeps] and
   [law_guarded_add_is_int_relation_keeps], below. Two calls on one
   scrutinee, for two variables of one other unit, meet two variants
   that name the two variables, and that meet makes the two aliases
   (types/flambda2_types.ml, lines 46 to 68 and 70 to 93;
   types/meet_and_n_way_join.ml, lines 1430 to 1440). A reading; not
   run. *)
Definition law_add_get_tag_relation_keeps : Prop :=
  relation_keeps (add_get_tag_relation F).

Definition law_add_is_int_relation_keeps : Prop :=
  relation_keeps (add_is_int_relation F).

(* THE TWO LAWS OF THE CONTRACT: the two statements above, where the
   library was given a resolver that answers no type for a name of
   another unit. *)
Definition law_guarded_add_get_tag_relation_keeps : Prop :=
  resolves_nothing M -> law_add_get_tag_relation_keeps.

Definition law_guarded_add_is_int_relation_keeps : Prop :=
  resolves_nothing M -> law_add_is_int_relation_keeps.

(* ----- The meet. --------------------------------------------------------- *)

(* A meet in the domain loses no value: a value of both types, under an
   admitted valuation that respects both, has the type answered, under
   a valuation that differs only on new variables, that the environment
   answered admits, and that respects the type answered. That valuation
   is valued in the environment answered, if the first was valued in
   the first environment. *)
Definition law_meet : Prop :=
  forall (te : tenv F) (t1 t2 : ty F) (answer : or_bottom (ty F * tenv F))
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    meet_in_domain te t1 t2 ->
    usable M statics valuation te t1 ->
    usable M statics valuation te t2 ->
    statics_valid statics ->
    admits M statics valuation te ->
    has_type M statics valuation v t1 ->
    has_type M statics valuation v t2 ->
    meet F te t1 t2 answer ->
    exists (t : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t, te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ has_type M statics valuation' v t
      /\ respected M statics valuation' t
      /\ (valued statics valuation te -> valued statics valuation' te').

(* The same with no domain. *)
Definition law_meet_unrestricted : Prop :=
  forall (te : tenv F) (t1 t2 : ty F) (answer : or_bottom (ty F * tenv F))
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    usable M statics valuation te t1 ->
    usable M statics valuation te t2 ->
    statics_valid statics ->
    admits M statics valuation te ->
    has_type M statics valuation v t1 ->
    has_type M statics valuation v t2 ->
    meet F te t1 t2 answer ->
    exists (t : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t, te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ has_type M statics valuation' v t
      /\ respected M statics valuation' t
      /\ (valued statics valuation te -> valued statics valuation' te').

(* It follows that, where a meet in the domain answers bottom, no value
   has both types under an admitted valuation that respects both. *)
Definition law_meet_bottom : Prop :=
  forall (te : tenv F) (t1 t2 : ty F) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    meet_in_domain te t1 t2 ->
    usable M statics valuation te t1 ->
    usable M statics valuation te t2 ->
    statics_valid statics ->
    admits M statics valuation te ->
    meet F te t1 t2 Bottom ->
    ~ (has_type M statics valuation v t1 /\ has_type M statics valuation v t2).

(* The same with no domain. *)
Definition law_meet_bottom_unrestricted : Prop :=
  forall (te : tenv F) (t1 t2 : ty F) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    usable M statics valuation te t1 ->
    usable M statics valuation te t2 ->
    statics_valid statics ->
    admits M statics valuation te ->
    meet F te t1 t2 Bottom ->
    ~ (has_type M statics valuation v t1 /\ has_type M statics valuation v t2).

(* The types met are of one kind. What the meet answers may be met
   again, and no name is lost.
   THIS STATEMENT IS NOT A LAW OF THE COMPILER'S LIBRARY WHERE TYPES OF
   ANOTHER UNIT ARE LOADED (B4's input, reached from a source). IT IS
   WHAT A CLIENT WITH A QUIET LOADER HAS. The law of the contract is
   [law_guarded_meet_keeps], below. The meet of the alias types of two
   variables of one other unit makes the alias of the comment of
   [law_add_equation_keeps], by the same function
   (types/env/meet_env.ml, lines 525 to 543). A reading; not run. *)
Definition law_meet_keeps : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    kind F t1 k ->
    kind F t2 k ->
    meet F te t1 t2 (Ok (t, te')) ->
    fits M te'
    /\ type_fits M te' t
    /\ kind F t k
    /\ forall n : name, knows M te n -> knows M te' n.

(* THE LAW OF THE CONTRACT: the statement above, where the library was
   given a resolver that answers no type for a name of another unit.
   [law_meet_shape] says that [meet_shape] is the meet, so this law
   is the law of [meet_shape] too. *)
Definition law_guarded_meet_keeps : Prop :=
  resolves_nothing M -> law_meet_keeps.

(* A meet that answers, in an environment that admits a valuation, was
   of two types of one kind. For the compiler: a meet of types of two
   kinds stops the run (types/env/meet_env.ml, lines 459 to 466). In an
   environment that is bottom a meet answers bottom, whatever the kinds
   are (types/meet_and_n_way_join.ml, lines 3166 to 3168). *)
Definition law_meet_one_kind : Prop :=
  forall (te : tenv F) (t1 t2 : ty F) (k1 k2 : flambda_kind)
    (answer : or_bottom (ty F * tenv F)) (statics : static_env)
    (valuation : env),
    admits M statics valuation te ->
    kind F t1 k1 ->
    kind F t2 k2 ->
    meet F te t1 t2 answer ->
    k1 = k2.

(* A meet that answers a type and an environment was of two types of
   one kind, whatever the environment is: nothing is asked of a
   valuation. For the compiler: the meet in an environment that is
   bottom answers bottom and no type, so a meet that answers a type
   was in an environment that is not bottom, where two kinds stop the
   run. *)
Definition law_meet_ok_one_kind : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (k1 k2 : flambda_kind),
    kind F t1 k1 ->
    kind F t2 k2 ->
    meet F te t1 t2 (Ok (t, te')) ->
    k1 = k2.

(* A meet whose first type is an alias type answers that type, where it
   does not answer bottom. Simplify meets the type of an argument, which
   is an alias type, with the type that the binder of the parameter
   gives, and records the type answered
   (simplify/env/continuation_uses_env.ml, lines 75 to 88). For the
   compiler: types/env/meet_env.ml, lines 469 to 476 and 511 to 543,
   answers [Left_input] or [Both_inputs] where the first type is an
   alias whose canonical simple is found. *)
Definition law_meet_of_alias : Prop :=
  forall (te te' : tenv F) (k : flambda_kind) (a : simple)
    (t1 t2 t : ty F),
    fits M te ->
    type_fits M te t1 ->
    alias_type_of F k a t1 ->
    meet F te t1 t2 (Ok (t, te')) ->
    t = t1.

(* A meet of the type that a binder gives with an alias type answers the
   alias type, where it does not answer bottom. Simplify does that meet
   before it gives a type to a parameter whose binder states a subkind
   (simplify/join_points.ml, lines 286 to 301). For the compiler:
   [Right_input] (types/env/meet_env.ml, lines 498 to 510). *)
Definition law_meet_with_alias : Prop :=
  forall (te te' : tenv F) (w : width) (k k' : flambda_kind)
    (ps : param_subkind) (a : simple) (t1 t2 t : ty F),
    fits M te ->
    type_fits M te t2 ->
    unknown_with_subkind F w k ps t1 ->
    alias_type_of F k' a t2 ->
    meet F te t1 t2 (Ok (t, te')) ->
    t = t2.

(* [meet_shape] is the meet, with the type answered dropped: where it
   answers an environment, the meet of the same arguments answers that
   environment with some type; where it answers bottom, the meet
   answers bottom. So the laws of the meet say what its two answers
   mean. Simplify calls it for a projection
   (simplify/simplify_common.ml, lines 56 to 72). For the compiler
   (types/meet.ml, lines 37 to 40): it answers bottom for an
   environment that is marked bottom, and the meet does so too
   (types/meet_and_n_way_join.ml, lines 3166 to 3168); for another
   environment it calls the meet. *)
Definition law_meet_shape : Prop :=
  forall (te : tenv F) (t shape : ty F),
    (forall te' : tenv F,
       meet_shape F te t shape (Ok te') ->
       exists t' : ty F, meet F te t shape (Ok (t', te')))
    /\ (meet_shape F te t shape Bottom -> meet F te t shape Bottom).

(* ----- The variables that may occur in terms. ---------------------------- *)

(* A variable that may occur in terms is one that the environment
   has. *)
Definition law_in_terms_known : Prop :=
  forall (te : tenv F) (x : variable),
    in_terms M te x -> knows M te (Name_var x).

(* No variable may occur in terms in the first environment. *)
Definition law_create_in_terms : Prop :=
  forall (te : tenv F) (x : variable), create F te -> ~ in_terms M te x.

(* After a new variable, the variables that may occur in terms are that
   variable and those before. *)
Definition law_add_variable_in_terms : Prop :=
  forall (te te' : tenv F) (x y : variable) (k : flambda_kind),
    fits M te ->
    add_variable F te x k te' ->
    (in_terms M te' y <-> y = x \/ in_terms M te y).

(* A symbol defined, an equation, a relation and a meet leave the
   variables that may occur in terms as they were: a variable that the
   library defines for itself may not occur in terms. *)
Definition law_add_symbol_definition_in_terms : Prop :=
  forall (te te' : tenv F) (sym : symbol) (x : variable),
    add_symbol_definition F te sym te' ->
    (in_terms M te' x <-> in_terms M te x).

Definition law_add_equation_in_terms : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind)
    (x : variable),
    fits M te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    (in_terms M te' x <-> in_terms M te x).

Definition relation_keeps_terms
    (add_relation : tenv F -> name -> simple -> tenv F -> Prop) : Prop :=
  forall (te te' : tenv F) (n : name) (scrutinee : simple) (x : variable),
    fits M te ->
    knows M te n ->
    kind_in M te n (Naked_number Kind_naked_immediate) ->
    simple_at_kind M te scrutinee Value ->
    add_relation te n scrutinee te' ->
    (in_terms M te' x <-> in_terms M te x).

Definition law_add_get_tag_relation_in_terms : Prop :=
  relation_keeps_terms (add_get_tag_relation F).

Definition law_add_is_int_relation_in_terms : Prop :=
  relation_keeps_terms (add_is_int_relation F).

Definition law_meet_in_terms : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (x : variable),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    meet F te t1 t2 (Ok (t, te')) ->
    (in_terms M te' x <-> in_terms M te x).

(* The simple answered for a simple of a term, if it is a variable, may
   occur in terms. For the compiler, by a reading (not proved): the
   element answered is the simple, where it is canonical at the name
   mode asked, or the earliest alias at that mode
   (types/env/aliases.ml, lines 828 to 916). THE CALL OF THE CONTRACT
   IS AT THE NORMAL NAME MODE, AND AT THAT MODE THE BINDING TIME
   RESOLVER IS NOT ASKED. The aliases that are compared are those at
   the mode asked (types/env/aliases.ml, lines 143 to 157 and 854 to
   871). A variable of another unit is at the mode of types
   (types/env/typing_env.ml, lines 529 to 533 and 804 to 807), so it
   is not among them, and the binding time resolver is asked only for
   two variables of one other unit (types/env/aliases.ml, lines 385 to
   430). A call at the mode of types can ask it; where it fails there,
   the simple given is answered (types/env/typing_env.ml, lines 977 to
   990). *)
Definition law_type_simple_in_term_in_terms : Prop :=
  forall (te : tenv F) (s : simple) (t : ty F) (y : variable),
    type_simple_in_term F te s (t, Var y) -> in_terms M te y.

(* ----- The names after a call. ------------------------------------------- *)

(* The second environment has no symbol that the first does not have. *)
Definition no_new_symbol (te te' : tenv F) : Prop :=
  forall sym : symbol,
    knows M te' (Name_symbol sym) -> knows M te (Name_symbol sym).

(* After a new variable, the environment has a name only if it is the
   variable or the environment had it before, and a name is at a kind
   only if it is the variable at its kind or the name was at the kind
   before. *)
Definition law_add_variable_names : Prop :=
  forall (te te' : tenv F) (x : variable) (k : flambda_kind),
    add_variable F te x k te' ->
    (forall n : name, knows M te' n -> n = Name_var x \/ knows M te n)
    /\ forall (n : name) (k' : flambda_kind),
         kind_in M te' n k' ->
         (n = Name_var x /\ k' = k) \/ kind_in M te n k'.

Definition law_add_equation_symbols : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    no_new_symbol te te'.

Definition relation_keeps_symbols
    (add_relation : tenv F -> name -> simple -> tenv F -> Prop) : Prop :=
  forall (te te' : tenv F) (n : name) (scrutinee : simple),
    fits M te ->
    knows M te n ->
    kind_in M te n (Naked_number Kind_naked_immediate) ->
    simple_at_kind M te scrutinee Value ->
    add_relation te n scrutinee te' ->
    no_new_symbol te te'.

Definition law_add_get_tag_relation_symbols : Prop :=
  relation_keeps_symbols (add_get_tag_relation F).

Definition law_add_is_int_relation_symbols : Prop :=
  relation_keeps_symbols (add_is_int_relation F).

(* A meet keeps the kinds of the names, and there is no new symbol. *)
Definition law_meet_names : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    meet F te t1 t2 (Ok (t, te')) ->
    (forall (n : name) (k : flambda_kind),
       kind_in M te n k -> kind_in M te' n k)
    /\ no_new_symbol te te'.

(* ----- More of the typing environment. ----------------------------------- *)

(* The second environment is the first, for all that the laws speak
   of: it has the invariant, and it has the names, the kinds, the
   variables that may occur in terms, the valuations and the stored
   variables of the first, holds equal what the first holds equal,
   is plain if the first is, and passes over what the first passes
   over; a type that the first may be given, it may be given. *)
Definition unchanged (te te' : tenv F) : Prop :=
  fits M te'
  /\ (forall n : name, knows M te' n <-> knows M te n)
  /\ (forall (n : name) (k : flambda_kind),
        kind_in M te' n k <-> kind_in M te n k)
  /\ (forall x : variable, in_terms M te' x <-> in_terms M te x)
  /\ (forall t : ty F, type_fits M te t -> type_fits M te' t)
  /\ (forall (statics : static_env) (valuation : env),
        admits M statics valuation te' <-> admits M statics valuation te)
  /\ (forall x : variable, stores M te' x <-> stores M te x)
  /\ (forall s1 s2 : simple,
        holds_equal M te' s1 s2 <-> holds_equal M te s1 s2)
  /\ (plain_env M te' <-> plain_env M te)
  /\ forall x : variable, passed_over M te x -> passed_over M te' x.

(* A new scope, the scope of the current level raised, and another code
   age relation: each answers the environment unchanged. *)
Definition law_increment_scope : Prop :=
  forall te te' : tenv F,
    fits M te -> increment_scope F te te' -> unchanged te te'.

Definition law_bump_current_level_scope : Prop :=
  forall te te' : tenv F,
    fits M te -> bump_current_level_scope F te te' -> unchanged te te'.

Definition law_with_code_age_relation : Prop :=
  forall (te te' : tenv F) (ages : code_ages F),
    fits M te -> with_code_age_relation F te ages te' -> unchanged te te'.

(* The type of one naked immediate is the type of the set of that
   one. *)
Definition law_this_naked_immediate : Prop :=
  forall (i : Z) (t : ty F),
    this_naked_immediate F i t -> these_naked_immediates F [i] t.

(* The type answered for a simple of a term is the alias type of the
   simple answered, at a kind at which the environment has that simple
   (types/env/typing_env.ml, lines 989 and 990). So, by the laws of
   [alias_type_of], the type holds a value under every valuation in
   which the simple answered has that value, and it may be given in
   every environment that has the simple at the kind
   ([term_type_in_later_environment]). *)
Definition law_type_simple_in_term_alias : Prop :=
  forall (te : tenv F) (s canonical : simple) (t : ty F),
    fits M te ->
    type_simple_in_term F te s (t, canonical) ->
    exists k : flambda_kind,
      alias_type_of F k canonical t /\ simple_at_kind M te canonical k.

(* The parameters are defined one after the other, each as a new
   variable ([add_variable]). *)
Fixpoint variables_added (te : tenv F)
    (params : list (variable * flambda_kind)) (te' : tenv F) : Prop :=
  match params with
  | [] => te' = te
  | param :: params =>
    exists te1 : tenv F,
      add_variable F te (fst param) (snd param) te1
      /\ variables_added te1 params te'
  end.

Definition law_add_definitions_of_params : Prop :=
  forall (te te' : tenv F) (params : list (variable * flambda_kind)),
    add_definitions_of_params F te params te' ->
    variables_added te params te'.

(* The types of the parameters are found one by one, each at the kind
   of its parameter ([find]). *)
Definition law_find_params : Prop :=
  forall (te : tenv F) (params : list (variable * flambda_kind))
    (ts : list (ty F)),
    find_params F te params ts ->
    Forall2
      (fun (param : variable * flambda_kind) (t : ty F) =>
         find F te (Name_var (fst param)) (Some (snd param)) t)
      params ts.

(* The equations of an extension in the domain are added, each true of
   the value of its name: a valuation that differs only on new
   variables is admitted. The domain has the extension with no equation
   only, so this law says no more than [law_add_env_extension_empty]. *)
(* CR-someday mshinwell: An extension that has an equation is left out.
   Simplify adds one for the variables that a join of two uses or more
   reports (simplify/join_points.ml, lines 96 to 125). *)
Definition law_add_env_extension : Prop :=
  forall (te te' : tenv F) (equations : list (name * ty F))
    (statics : static_env) (valuation : env),
    fits M te ->
    extension_in_domain equations ->
    (forall (n : name) (t : ty F),
       In (n, t) equations ->
       knows M te n
       /\ usable M statics valuation te t
       /\ exists v : value,
            value_of valuation n = Some v
            /\ has_type M statics valuation v t) ->
    statics_valid statics ->
    admits M statics valuation te ->
    add_env_extension F te equations te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* The same with no domain. THE LAW IS OF THE ANSWER, WHERE THERE IS
   ONE. With its heavy checks (ui/flambda_features.ml, lines 180 to
   183) the compiler stops where an extension is made that gives a
   name the alias type of that name
   (types/env/typing_env_extension.ml, lines 35 to 37 and 43 to 46;
   types/grammar/more_type_creators.ml, lines 474 to 480): no
   extension is made, so there is no call and no answer. With no heavy
   checks the law held of the compiler with the mended meet on the
   353,512 such inputs of a test
   (overnight-8dec/stream-b/b4/LAWS-AS-TESTS-3.md, section 2, item
   6). *)
Definition law_add_env_extension_unrestricted : Prop :=
  forall (te te' : tenv F) (equations : list (name * ty F))
    (statics : static_env) (valuation : env),
    fits M te ->
    (forall (n : name) (t : ty F),
       In (n, t) equations ->
       knows M te n
       /\ usable M statics valuation te t
       /\ exists v : value,
            value_of valuation n = Some v
            /\ has_type M statics valuation v t) ->
    statics_valid statics ->
    admits M statics valuation te ->
    add_env_extension F te equations te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued statics valuation te -> valued statics valuation' te').

(* The extension with no equation answers the environment
   unchanged. *)
Definition law_add_env_extension_empty : Prop :=
  forall te te' : tenv F,
    fits M te -> add_env_extension F te [] te' -> unchanged te te'.

(* It keeps the invariant, the names, their kinds and the variables
   that may occur in terms, and there is no new symbol. The type of each
   equation is of the kind at which the environment has the name.
   THIS STATEMENT IS NOT A LAW OF THE COMPILER'S LIBRARY WHERE TYPES OF
   ANOTHER UNIT ARE LOADED (B4's input, reached from a source). IT IS
   WHAT A CLIENT WITH A QUIET LOADER HAS. The law of the contract is
   [law_guarded_add_env_extension_keeps], below. An extension is added
   equation by equation (types/env/meet_env.ml, lines 320 to 322), so
   the input of the comment of [law_add_equation_keeps] is an input of
   this call. A reading; not run. *)
Definition law_add_env_extension_keeps : Prop :=
  forall (te te' : tenv F) (equations : list (name * ty F)),
    fits M te ->
    (forall (n : name) (t : ty F),
       In (n, t) equations ->
       knows M te n
       /\ type_fits M te t
       /\ exists k : flambda_kind, kind F t k /\ kind_in M te n k) ->
    add_env_extension F te equations te' ->
    fits M te'
    /\ (forall n : name, knows M te n -> knows M te' n)
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M te n k -> kind_in M te' n k)
    /\ (forall x : variable, in_terms M te' x <-> in_terms M te x)
    /\ no_new_symbol te te'.

(* THE LAW OF THE CONTRACT: the statement above, where the library was
   given a resolver that answers no type for a name of another unit.
   The extension with no equation needs no premise
   ([law_add_env_extension_empty]). *)
Definition law_guarded_add_env_extension_keeps : Prop :=
  resolves_nothing M -> law_add_env_extension_keeps.

(* The canonical simple at the normal name mode has the value of the
   simple asked about and, if it is a variable, may occur in terms. No
   law is of the answer [None], the exception [Not_found]: Simplify then
   makes a new parameter for the name, and needs no fact for that. *)
Definition law_get_canonical_simple : Prop :=
  forall (te : tenv F) (s canonical : simple) (statics : static_env)
    (valuation : env),
    admits M statics valuation te ->
    get_canonical_simple F te s (Some canonical) ->
    eval_simple valuation canonical = eval_simple valuation s.

Definition law_get_canonical_simple_in_terms : Prop :=
  forall (te : tenv F) (s : simple) (y : variable),
    get_canonical_simple F te s (Some (Var y)) -> in_terms M te y.

(* ----- What an environment holds equal. ---------------------------------- *)

(* Two simples that the environment holds equal have one value, or no
   value, under every valuation that the environment admits. *)
Definition law_equal_forces : Prop :=
  forall (te : tenv F) (s1 s2 : simple) (statics : static_env)
    (valuation : env),
    holds_equal M te s1 s2 ->
    admits M statics valuation te ->
    eval_simple valuation s1 = eval_simple valuation s2.

(* The simple is held equal to no variable that the library has from
   the start. For the compiler: the class of the simple, in the aliases
   of the environment, has no variable of another unit. *)
Definition local_class (te : tenv F) (s : simple) : Prop :=
  forall y : variable,
    imported M (Name_var y) -> ~ holds_equal M te s (Var y).

(* The environment holds every two simples equal. For the compiler: it
   is bottom. *)
Definition holds_all_equal (te : tenv F) : Prop :=
  forall s1 s2 : simple, holds_equal M te s1 s2.

(* An equation that gives a name the alias type of a simple: the
   environment answered holds the name and the simple equal, where the
   name or the simple is held equal to no variable that the library has
   from the start, or the environment holds every two simples equal.
   THE PREMISE IS THERE FOR THE COMPILER, by a reading and a run
   (tmp/PLAN/rearr/types-contract/keeps-fits-resolver-1/
   KEEPS-FITS-RESOLVER-1.md, section 5;
   overnight-8dec/stream-b/b4/out/r3t-r4-alias-units.out, a run; not
   proved). The compiler makes the alias between the CANONICAL ELEMENTS
   of the name and of the simple (types/env/meet_env.ml, lines 304 to
   312). Where those are two variables of one other unit, it asks
   their order of the environment that the resolver answers for that
   unit (types/env/aliases.ml, lines 385 to 430 and 698 to 704;
   types/env/typing_env.ml, lines 323 to 335); where the resolver
   answers none, IT DROPS THE ALIAS and answers the environment that
   it was given (types/env/typing_env.ml, lines 884 to 893;
   types/env/meet_env.ml, lines 278 to 284). The canonical element of
   a simple is in its class, so the premise shuts that case out. It
   shuts out more than the compiler needs: two variables of two
   different units, which the compiler does make equal. The contract
   has no word for the unit of a variable.
   An environment that holds every two simples equal is bottom for the
   compiler, and the answer of an equation in it is bottom
   (types/env/typing_env.ml, lines 119, 135 and 359).
   WHO GIVES THE PREMISE. For a variable that the environment has
   given no type, [law_untyped_alone], below. For another name no law
   gives it: no law says that a variable is not one that the library
   has from the start. A client declares it. *)
Definition law_alias_made : Prop :=
  forall (te te' : tenv F) (n : name) (a : simple) (k : flambda_kind)
    (t : ty F),
    fits M te ->
    local_class te (simple_of_name n) \/ local_class te a
    \/ holds_all_equal te ->
    alias_type_of F k a t ->
    add_equation F te n t te' ->
    holds_equal M te' (simple_of_name n) a.

(* A variable that the environment has given no type is held equal to
   no variable that the library has from the start, or the environment
   holds every two simples equal. So an alias equation on it has the
   premise of [law_alias_made]. For the compiler, by a reading
   (tmp/PLAN/rearr/types-contract/untyped-alone-1/UNTYPED-ALONE-1.md;
   not proved, no case run): along the three rules of [untyped], in an
   environment that is not bottom, the variable has the unknown type
   and is alone in its class of the aliases; it is of the current
   unit (types/env/typing_env.ml, lines 647 to 654). THE LAW DOES NOT
   REACH a parameter whose binder states a subkind: Simplify gives it
   its type after a meet with the binder's type
   (simplify/join_points.ml, lines 286 to 301), and [untyped] has no
   rule for a meet. *)
Definition law_untyped_alone : Prop :=
  forall (te : tenv F) (x : variable) (k : flambda_kind),
    untyped te x k -> local_class te (Var x) \/ holds_all_equal te.

(* What the first environment holds equal, the second holds equal. *)
Definition keeps_equal (te te' : tenv F) : Prop :=
  forall s1 s2 : simple, holds_equal M te s1 s2 -> holds_equal M te' s1 s2.

(* The inputs of a join: the fork and every use have the invariant, the
   uses have identifiers that differ, and every use is joinable with the
   fork in the context. *)
Definition join_inputs_fit (fork : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) : Prop :=
  fits M fork
  /\ NoDup (map snd uses)
  /\ forall (use : tenv F) (id : use_id F),
       In (use, id) uses -> fits M use /\ joinable M fork context use.

(* The second environment is the answer of one call on the first: a new
   variable that the first does not have, a new symbol, an equation, a
   relation, a meet, an extension, or a join whose fork is the first
   and whose inputs fit. Nothing is said here of what a use of the join
   holds equal. *)
Inductive call_step : tenv F -> tenv F -> Prop :=
  | Step_variable (te te' : tenv F) (x : variable) (k : flambda_kind) :
    ~ knows M te (Name_var x) ->
    add_variable F te x k te' ->
    call_step te te'
  | Step_symbol (te te' : tenv F) (sym : symbol) :
    add_symbol_definition F te sym te' -> call_step te te'
  | Step_equation (te te' : tenv F) (n : name) (t : ty F) :
    add_equation F te n t te' -> call_step te te'
  | Step_get_tag (te te' : tenv F) (n : name) (scrutinee : simple) :
    add_get_tag_relation F te n scrutinee te' -> call_step te te'
  | Step_is_int (te te' : tenv F) (n : name) (scrutinee : simple) :
    add_is_int_relation F te n scrutinee te' -> call_step te te'
  | Step_meet (te te' : tenv F) (t1 t2 t : ty F) :
    meet F te t1 t2 (Ok (t, te')) -> call_step te te'
  | Step_extension (te te' : tenv F) (equations : list (name * ty F)) :
    add_env_extension F te equations te' -> call_step te te'
  | Step_join (fork te' : tenv F) (context : join_context F)
      (uses : list (tenv F * use_id F)) (a : analysis F) :
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    call_step fork te'.

(* Such a call, on an environment that has the invariant, keeps what
   the environment holds equal. *)
Definition law_call_keeps_equal : Prop :=
  forall te te' : tenv F,
    fits M te -> call_step te te' -> keeps_equal te te'.

(* ----- A variable that is passed over. ----------------------------------- *)

(* What Simplify does at a [Let] of a simple
   (simplify/simplify_named.ml, lines 77 to 81, and
   simplify/env/downwards_env.ml, lines 422 to 426): the type of the
   simple in a term is asked, the variable of the [Let] is defined at
   the kind of that type, and it is given that type. The environment
   answered passes the variable over, where the first environment
   admits a valuation: an environment that is bottom answers the
   variable itself. *)
Definition law_passed_over_made : Prop :=
  forall (te te1 te2 : tenv F) (s c : simple) (t : ty F) (x : variable)
    (k : flambda_kind) (statics : static_env) (valuation : env),
    fits M te ->
    admits M statics valuation te ->
    ~ knows M te (Name_var x) ->
    type_simple_in_term F te s (t, c) ->
    kind F t k ->
    add_variable F te x k te1 ->
    add_equation F te1 (Name_var x) t te2 ->
    passed_over M te2 x.

(* A call of [call_step], on an environment that has the invariant,
   keeps what the environment passes over. *)
Definition law_call_keeps_passed_over : Prop :=
  forall (te te' : tenv F) (x : variable),
    fits M te -> call_step te te' -> passed_over M te x ->
    passed_over M te' x.

(* A variable that an environment passes over is not the simple that
   the environment answers for a simple of a term, and not a canonical
   simple at the normal name mode. *)
Definition law_passed_over_not_answered : Prop :=
  forall (te : tenv F) (x : variable),
    fits M te ->
    passed_over M te x ->
    (forall (s c : simple) (t : ty F),
       type_simple_in_term F te s (t, c) -> c <> Var x)
    /\ forall s c : simple,
         get_canonical_simple F te s (Some c) -> c <> Var x.

(* ----- A new variable, and what is plain. -------------------------------- *)

(* What Simplify does for the variable of a [Let]
   (simplify/env/downwards_env.ml, lines 422 to 426): the variable is
   defined, and then given a type. The environment answered has no name
   but the variable and those that the first had, and stores no other
   variable, but one that the library has from the start. There is no
   premise on what is plain. For the compiler: a
   variable that is just defined has the unknown type
   (types/env/typing_env.ml, lines 670 to 672), and a meet with the
   unknown type answers at once (types/meet_and_n_way_join.ml, lines
   1082 to 1095). *)
Definition law_new_variable_equation : Prop :=
  forall (te te1 te' : tenv F) (x : variable) (k : flambda_kind) (t : ty F),
    fits M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te1 ->
    type_fits M te1 t ->
    kind F t k ->
    add_equation F te1 (Name_var x) t te' ->
    (forall n : name, knows M te' n -> n = Name_var x \/ knows M te n)
    /\ forall y : variable,
         stores M te' y ->
         y = x \/ stores M te y \/ imported M (Name_var y).

(* The second environment has no variable that the first does not have,
   and stores none that the first does not store, but a variable that
   the library has from the start. For the compiler: an equation or a
   meet whose type names a variable of another unit may put that
   variable in the map (types/env/typing_env.ml, lines 794 to 807); the
   environment has such a variable from the start. *)
Definition no_new_variable (te te' : tenv F) : Prop :=
  (forall x : variable, knows M te' (Name_var x) -> knows M te (Name_var x))
  /\ forall x : variable,
       stores M te' x -> stores M te x \/ imported M (Name_var x).

(* An equation on a variable that the environment has given no type
   brings in no variable, whatever the type and the environment are. *)
Definition law_untyped_equation : Prop :=
  forall (te te' : tenv F) (x : variable) (k : flambda_kind) (t : ty F),
    fits M te ->
    untyped te x k ->
    type_fits M te t ->
    kind F t k ->
    add_equation F te (Name_var x) t te' ->
    no_new_variable te te'.

(* PLAIN AND MILD. For the compiler, by a reading of its meet and by
   runs (overnight-8dec/stream-b/b3/WHEN-THE-MEET-DEFINES-A-VARIABLE-1.md,
   MEET-WITH-THE-KINDS-HEAD-1.md, PLAIN-MILD-PAIR-1.md and
   FLAT-PLAIN-1.md; not proved).
   The meet defines a variable only where it joins the environments of
   two alternatives that are both left (types/meet_and_n_way_join.ml,
   lines 255 to 279, 350 to 365 and 450 to 467).
   A type is PLAIN if it is FLAT: an alias type; or a type that has no
   name in it and at most one type inside it: a variant with no block,
   a set of naked immediates, a boxed number whose contents are
   unknown, the unknown type, and the type that a binder gives for a
   value of the subkind that states nothing. These are the types that
   the creators of [law_plain_creators] make. ONE TYPE MORE IS FLAT,
   THE SHAPE OF A TAGGED IMMEDIATE: a value that is not null, a variant
   with no block, no extension and no variable of [Is_int] or of the
   tag, whose immediates are an alias type
   ([law_tagged_immediate_alias_to_plain]). Of the types of the kind
   [Value] that may be null, only the type of a binder that states
   nothing is among them: no creator law makes a variant or a boxed
   number that may be null plain. A meet with a flat type opens at
   most one pair of types inside, and meets no name twice.
   PLAIN IS NOT "ONE CASE AT EVERY DEPTH". A block with one case whose
   two fields are aliases of one variable is not plain: its meet with a
   block whose two fields have two cases each gives the variable the
   type of the first field and then meets that type with the second;
   two cases are left, and a variable is defined (PLAIN-MILD-PAIR-1.md,
   a run).
   A type is MILD if it has no extension and no variable of a tag or of
   [Is_int]. A type of naked immediates that names a relation (the
   result of [Is_int] or of [Get_tag] of a name) is not mild. An
   environment is plain if the types that it has for its names are
   plain, and so are the types that its resolver answers for the names
   of other units. *)

(* A plain type is mild. *)
Definition law_plain_mild : Prop := forall t : ty F, plain M t -> mild M t.

(* What a binder states, where the type that it gives is plain: the
   kind is not [Value]; or the binder states nothing ([any_value] of
   the model: the value may be null, and its subkind states nothing);
   or it states a value that is not null, whose subkind states nothing
   or states a tagged immediate or a boxed number. *)
(* CR-someday mshinwell: A binder that states a variant is left out:
   the type that the compiler gives it is not plain. A tagged immediate
   and a boxed number that may be null are left out: a type of the
   compiler that may be null has two alternatives
   (types/meet_and_n_way_join.ml, lines 1149 to 1178). *)
Definition plain_subkind (k : flambda_kind) (ps : param_subkind) : Prop :=
  k <> Value
  \/ ps = (true, Subkind_anything)
  \/ ps = (false, Subkind_anything)
  \/ ps = (false, Subkind_tagged_immediate)
  \/ exists n : boxable_number, ps = (false, Subkind_boxed_number n).

(* The types that these creators make are plain: an alias type, the
   type of one tagged immediate and of one naked immediate, a type of
   tagged immediates and of naked immediates, the type of every tagged
   immediate, the type unknown, and the type that a binder gives where
   what it states is in [plain_subkind]; and the type bottom. The type
   of a binder that states nothing is not the unknown type, and it may
   be null (types/grammar/more_type_creators.ml, lines 508 to 511 and
   627 to 632). A meet with the type bottom answers bottom at once
   (types/meet_and_n_way_join.ml, lines 1082 to 1085), and an equation
   of it answers an environment that is bottom
   (overnight-8dec/stream-b/b3/DOMAIN-RUNS-1.md, a run). *)
Definition law_plain_creators : Prop :=
  (forall (k : flambda_kind) (s : simple) (t : ty F),
     alias_type_of F k s t -> plain M t)
  /\ (forall (i : Z) (t : ty F), this_tagged_immediate F i t -> plain M t)
  /\ (forall (i : Z) (t : ty F), this_naked_immediate F i t -> plain M t)
  /\ (forall (imms : list Z) (t : ty F),
        these_tagged_immediates F imms t -> plain M t)
  /\ (forall (imms : list Z) (t : ty F),
        these_naked_immediates F imms t -> plain M t)
  /\ (forall t : ty F, any_tagged_immediate F t -> plain M t)
  /\ (forall (k : flambda_kind) (t : ty F), unknown F k t -> plain M t)
  /\ (forall (w : width) (k : flambda_kind) (ps : param_subkind)
        (t : ty F),
        plain_subkind k ps -> unknown_with_subkind F w k ps t -> plain M t)
  /\ forall (k : flambda_kind) (t : ty F), bottom F k t -> plain M t.

(* The type that [tagged_immediate_alias_to] makes is plain. It names a
   variable, and it is not an alias type. THE LAW SAYS OF WHICH CLASS
   THE TYPE IS. It does not say that every meet with the type brings
   in no variable: that is [law_meet_plain], in its domain. For the
   compiler, by a reading (tmp/PLAN/rearr/types-contract/
   untag-imm-read-1/UNTAG-IMM-READ-1.md, sections 1 and 4; not
   proved), IN A PLAIN ENVIRONMENT WITH A MILD OTHER TYPE: the type
   cannot be null and has no block, so in a meet with it one side of
   each disjunction is bottom, and no join inside the meet is reached;
   the one pair of types that the meet opens is the alias type of the
   variable with the immediates of the other type. OUTSIDE THAT DOMAIN
   A JOIN CAN BE REACHED: the meet of two variants adds the extensions
   of the other type before it meets the parts
   (types/meet_and_n_way_join.ml, lines 272 to 302 and 1442 to 1516),
   and a meet that such an extension causes can join the cases that
   are left (lines 350 to 356). A run on the compiler at the stable
   tip found no variable defined in the calls of the meet, of the
   equation and of the arm of a [Switch] that it made. Its joins of
   one use are not such calls: the answer of nine of the ten defines
   the variable that the use brought
   (overnight-8dec/stream-b/b3/UNTAG-IMM-ON-THE-COMPILER-1.md). For
   the model with the n-way join inside the meet the law is proved
   (overnight-8dec/stream-b/b2/domain-wide/ and
   nway-first-class-wide-29/, B2S's seal 32). So
   [let u = %untag_imm o] and a [Switch] on u keep an environment
   plain ([untag_let_step], [switch_arm_in_plain_environment]). *)
Definition law_tagged_immediate_alias_to_plain : Prop :=
  forall (u : variable) (t : ty F),
    tagged_immediate_alias_to F u t -> plain M t.

(* The type that [tag_immediate] makes of an alias type is plain: it is
   the shape of a tagged immediate (the comment PLAIN AND MILD), for
   the alias type of a variable, of a symbol or of a constant. For a
   variable it is the type that [tagged_immediate_alias_to] makes
   (types/grammar/type_grammar.ml, lines 4726 to 4728). For a naked
   immediate constant an equation of it makes the name an alias of the
   tagged constant (tmp/PLAN/rearr/types-contract/untag-imm-read-1/
   UNTAG-IMM-READ-1.md, section 6, a reading; not proved). For the
   model with the n-way join inside the meet it is proved
   (overnight-8dec/stream-b/b2/domain-wide/TagImm.v, B2S's seal
   32). *)
Definition law_tag_immediate_plain : Prop :=
  forall (k : flambda_kind) (s : simple) (t tagged : ty F),
    alias_type_of F k s t -> tag_immediate F t tagged -> plain M tagged.

(* The first environment is plain, where the resolver answers nothing.
   For the compiler: a first environment has, for a name of another
   unit, the type that its resolver answers (types/env/typing_env.ml,
   lines 431 to 468), and that type need not be flat. Where the
   resolver answers nothing, it has for such a name the type of a
   symbol or the unknown type. *)
Definition law_create_plain : Prop :=
  resolves_nothing M -> forall te : tenv F, create F te -> plain_env M te.

(* A new variable and a new symbol keep an environment plain. *)
Definition law_plain_env_kept : Prop :=
  (forall (te te' : tenv F) (x : variable) (k : flambda_kind),
     add_variable F te x k te' -> plain_env M te -> plain_env M te')
  /\ forall (te te' : tenv F) (sym : symbol),
       add_symbol_definition F te sym te' ->
       plain_env M te ->
       plain_env M te'.

(* An equation of a mild type in a plain environment brings in no
   variable: the type that the environment has for the name is plain.
   If the type given is plain, the environment answered is plain. The
   other premises are those of [law_add_equation_keeps]. *)
Definition law_add_equation_plain : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind),
    fits M te ->
    plain_env M te ->
    type_fits M te t ->
    mild M t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    no_new_variable te te' /\ (plain M t -> plain_env M te').

(* A meet, in a plain environment, of a plain type with a mild type,
   in either order, that answers an environment, brings in no variable.
   If both types are plain, the environment and the type answered are
   plain. The other premises are those of [law_meet_keeps]. *)
Definition law_meet_plain : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (k : flambda_kind),
    fits M te ->
    plain_env M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    (plain M t1 /\ mild M t2) \/ (mild M t1 /\ plain M t2) ->
    kind F t1 k ->
    kind F t2 k ->
    meet F te t1 t2 (Ok (t, te')) ->
    no_new_variable te te'
    /\ (plain M t1 -> plain M t2 -> plain_env M te' /\ plain M t).

(* A meet, in either order, with a type that a binder gives where it
   states nothing, brings in no variable, whatever the other type and
   the environment are. Simplify does such a meet at a use of a
   continuation (simplify/env/continuation_uses_env.ml, lines 75 to
   88). For the compiler, by a reading and, for the kind [Value], a run
   (overnight-8dec/stream-b/b3/MEET-WITH-THE-KINDS-HEAD-1.md; not
   proved): the part of that type that is not null is unknown, so the
   meet opens nothing of the other type. Where that type may be null
   and the other type too, the meet joins two environments in which
   nothing is new, and that join answers the environment that it was
   given (tmp/PLAN/rearr/types-contract/join-of-nothing-1/JOIN-OF-NOTHING-1.md,
   a reading). The other premises are those of [law_meet_keeps]. *)
Definition law_meet_binder_states_nothing : Prop :=
  forall (te te' : tenv F) (binder other t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te binder ->
    type_fits M te other ->
    binder_type_of_nothing binder ->
    kind F binder k ->
    kind F other k ->
    meet F te binder other (Ok (t, te'))
    \/ meet F te other binder (Ok (t, te')) ->
    no_new_variable te te'.

(* ----- The provers and the meet shortcuts: the two forms. ---------------- *)

(* A prover: what it answers with [Proved] holds of every value of the
   type. Nothing is said of the answer [Unknown]. *)
Definition prover_law {A : Type}
    (prover : tenv F -> ty F -> proof A -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  forall (te : tenv F) (t : ty F) (x : A) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    usable M statics valuation te t ->
    admits M statics valuation te ->
    has_type M statics valuation v t ->
    prover te t (Proved x) ->
    holds statics valuation x v.

(* A meet shortcut, with its domain: what it answers with
   [Known_result] holds of every value of the type that is in the
   domain, and where it answers [Invalid] no value of the type is in the
   domain. Nothing is said of the answer [Need_meet]. *)
Definition shortcut_law {A : Type}
    (shortcut_ : tenv F -> ty F -> shortcut A -> Prop)
    (domain : static_env -> value -> Prop)
    (holds : static_env -> env -> A -> value -> Prop) : Prop :=
  forall (te : tenv F) (t : ty F) (statics : static_env) (valuation : env)
    (v : value),
    fits M te ->
    usable M statics valuation te t ->
    admits M statics valuation te ->
    has_type M statics valuation v t ->
    domain statics v ->
    (forall x : A, shortcut_ te t (Known_result x) ->
       holds statics valuation x v)
    /\ ~ shortcut_ te t Invalid.

Definition law_prove_equals_tagged_immediates : Prop :=
  prover_law (prove_equals_tagged_immediates F)
    (fun _ _ => tagged_immediate_in).

Definition law_meet_equals_tagged_immediates : Prop :=
  shortcut_law (meet_equals_tagged_immediates F)
    (fun _ => is_tagged_immediate)
    (fun _ _ => tagged_immediate_in).

(* ----- The join at a join point. ----------------------------------------- *)

(* The use stores every variable that the join brought into its answer
   from the uses: a variable that the answer stores, that the fork does
   not store, and that some use stores. *)
(* CR-someday mshinwell: The law of the values of the join, which takes
   this premise, leaves out a use that does not have a variable that
   the join brought in from another use. *)
Definition brought_in_known (fork te' use : tenv F)
    (uses : list (tenv F * use_id F)) : Prop :=
  forall x : variable,
    stores M te' x ->
    ~ stores M fork x ->
    (exists (other : tenv F) (id : use_id F),
       In (other, id) uses /\ stores M other x) ->
    stores M use x.

(* The join answers an analysis. *)
Definition law_join_answers_analysis : Prop :=
  forall (fork te' : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (a : option (analysis F)),
    cut_and_n_way_join F fork context uses (te', a) -> a <> None.

(* An environment that is made from another by calls that bring in no
   symbol: a call that answers the environment unchanged, a new
   variable, an equation, a meet, an extension, and a join at a fork
   that is so made. *)
(* CR-someday mshinwell: A use that defines a symbol after the fork is
   left out, and so is a use that adds a relation. Simplify gives such a
   symbol to the fork before the join (simplify/join_points.ml, line
   401). *)
Inductive made_from (base : tenv F) : tenv F -> Prop :=
  | Made_base : made_from base base
  | Made_unchanged (te te' : tenv F) :
    made_from base te -> unchanged te te' -> made_from base te'
  | Made_variable (te te' : tenv F) (x : variable) (k : flambda_kind) :
    made_from base te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te' ->
    made_from base te'
  | Made_equation (te te' : tenv F) (n : name) (t : ty F)
      (k : flambda_kind) :
    made_from base te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    made_from base te'
  | Made_meet (te te' : tenv F) (t1 t2 t : ty F) (k : flambda_kind) :
    made_from base te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    kind F t1 k ->
    kind F t2 k ->
    meet F te t1 t2 (Ok (t, te')) ->
    made_from base te'
  | Made_extension (te te' : tenv F) (equations : list (name * ty F)) :
    made_from base te ->
    (forall (n : name) (t : ty F),
       In (n, t) equations ->
       knows M te n
       /\ type_fits M te t
       /\ exists k : flambda_kind, kind F t k /\ kind_in M te n k) ->
    add_env_extension F te equations te' ->
    made_from base te'
  | Made_join (fork te' : tenv F) (context : join_context F)
      (uses : list (tenv F * use_id F)) (a : analysis F)
      (created : list (name * flambda_kind * list (use_id F * simple))) :
    made_from base fork ->
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    created_at_join F a created ->
    made_from base te'.

(* The use comes from the fork as Simplify makes the two
   (simplify/join_points.ml, lines 308 to 317 and 411 to 414): there is
   an environment that has the invariant, from which the fork is made
   by the definitions of the parameters alone, and the use by calls. So
   the fork has no equation that the use does not have. *)
Definition use_of_fork (fork use : tenv F) : Prop :=
  exists (base : tenv F) (params : list (variable * flambda_kind)),
    fits M base /\ variables_added base params fork /\ made_from base use.

(* THE DOMAIN OF THE JOIN: one use, which comes from the fork; the fork
   and the use are plain. The join adds the equations of the use to
   the fork through the meet (types/env/join_env.ml, lines 1799 to
   1804). For the compiler, by a run
   (overnight-8dec/stream-b/b3/DOMAIN-RUNS-1.md; not proved): the
   answer of such a join has no variable but those of the fork and of
   the use, its types are flat, and no case of a type of the use is
   lost. *)
(* CR-someday mshinwell: A join of two uses or more is left out. *)
Definition join_in_domain (fork : tenv F) (uses : list (tenv F * use_id F))
    : Prop :=
  plain_env M fork
  /\ exists (use : tenv F) (id : use_id F),
       uses = [(use, id)] /\ plain_env M use /\ use_of_fork fork use.

(* What a use admits, the answer admits, in the domain, where the test
   of the analysis answers [true] and the use has the variables that
   the join brought in: a valuation that the use and the fork admit,
   and that gives a value to every variable that either has, extends,
   on variables that neither has, to one that the answer admits, that
   is valued in the answer, and in which each reported variable holds
   the value of its definition at that use. *)
Definition law_join : Prop :=
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (statics : static_env) (valuation : env),
    join_inputs_fit fork context uses ->
    join_in_domain fork uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    kept_defined_at_uses F fork context uses a true ->
    created_at_join F a created ->
    In (use, id) uses ->
    brought_in_known fork te' use uses ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued statics valuation use ->
    valued statics valuation fork ->
    exists valuation' : env,
      extended M use valuation valuation'
      /\ extended M fork valuation valuation'
      /\ admits M statics valuation' te'
      /\ valued statics valuation' te'
      /\ forall (n : name) (k : flambda_kind)
           (definitions : list (use_id F * simple)) (s : simple) (v : value),
           In (n, k, definitions) created ->
           In (id, s) definitions ->
           eval_simple valuation s = Some v ->
           value_of valuation' n = Some v.

(* The same with no domain. *)
Definition law_join_unrestricted : Prop :=
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (statics : static_env) (valuation : env),
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    kept_defined_at_uses F fork context uses a true ->
    created_at_join F a created ->
    In (use, id) uses ->
    brought_in_known fork te' use uses ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued statics valuation use ->
    valued statics valuation fork ->
    exists valuation' : env,
      extended M use valuation valuation'
      /\ extended M fork valuation valuation'
      /\ admits M statics valuation' te'
      /\ valued statics valuation' te'
      /\ forall (n : name) (k : flambda_kind)
           (definitions : list (use_id F * simple)) (s : simple) (v : value),
           In (n, k, definitions) created ->
           In (id, s) definitions ->
           eval_simple valuation s = Some v ->
           value_of valuation' n = Some v.

(* A join in the domain: the answer has no variable but those of the
   fork and of the use, and stores no other, but one that the library
   has from the start. For the compiler, by a reading and a count
   (overnight-8dec/stream-b/b3/JOIN-VARIABLES-COUNT-1.md; not proved):
   a join of one use makes no variable of its own, and the variables
   that it brings in are those of the use. *)
Definition law_join_one_use_variables : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F),
    join_inputs_fit fork context [(use, id)] ->
    join_in_domain fork [(use, id)] ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    (forall x : variable,
       knows M te' (Name_var x) ->
       knows M fork (Name_var x) \/ knows M use (Name_var x))
    /\ forall x : variable,
         stores M te' x ->
         stores M fork x \/ stores M use x \/ imported M (Name_var x).

(* The answer of a join in the domain is plain. *)
Definition law_join_one_use_plain : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F),
    join_inputs_fit fork context [(use, id)] ->
    join_in_domain fork [(use, id)] ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    plain_env M te'.

(* With one use, the test of the analysis answers [true]. *)
Definition law_kept_defined_at_one_use : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F),
    join_inputs_fit fork context [(use, id)] ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    kept_defined_at_uses F fork context [(use, id)] a true.

(* With one use, the folds of the analysis report no variable. So
   Simplify makes no extra parameter for a continuation that has one
   use (simplify/join_points.ml, lines 96 to 125). *)
Definition law_one_use_reports_nothing : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple))),
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    created_at_join F a created ->
    created = [].

(* The answer has the invariant, every name of the fork at its kind, and
   each reported variable that has a definition at some use, at the kind
   that the analysis says.
   THIS STATEMENT IS NOT SHOWN TO BE A LAW OF THE COMPILER'S LIBRARY
   WHERE TYPES OF ANOTHER UNIT ARE LOADED (B4's input, reached from a
   source). IT IS WHAT A CLIENT WITH A QUIET LOADER HAS. The law of
   the contract is [law_guarded_join_keeps], below. *)
Definition law_join_keeps : Prop :=
  forall (fork te' : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple))),
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    created_at_join F a created ->
    fits M te'
    /\ (forall n : name, knows M fork n -> knows M te' n)
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M fork n k -> kind_in M te' n k)
    /\ forall (n : name) (k : flambda_kind)
         (definitions : list (use_id F * simple)),
         In (n, k, definitions) created ->
         definitions <> [] ->
         knows M te' n /\ kind_in M te' n k.

(* THE LAW OF THE CONTRACT: the statement above, where the library was
   given a resolver that answers no type for a name of another unit.
   IT IS GUARDED BECAUSE THE JOIN WAS NOT READ LINE BY LINE: the join
   adds the equations of the uses to the fork as an extension
   (types/env/join_env.ml, lines 1798 to 1803), and it is not shown
   that it cannot make the alias of the comment of
   [law_add_equation_keeps]. *)
Definition law_guarded_join_keeps : Prop :=
  resolves_nothing M -> law_join_keeps.

(* The definition of a reported variable at a use is a simple that the
   use has, at the kind of the variable. Simplify passes it as an
   argument at that use (simplify/join_points.ml, lines 104 to 110). The
   name mode is not said: [knows] is of any name mode. *)
Definition law_created_defined_at_uses : Prop :=
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (n : name) (k : flambda_kind) (definitions : list (use_id F * simple))
    (s : simple),
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    created_at_join F a created ->
    In (use, id) uses ->
    In (n, k, definitions) created ->
    In (id, s) definitions ->
    simple_at_kind M use s k.

(* The definition of a reported variable at a use, if it is a variable,
   may occur in terms at that use: Simplify passes it as an argument
   there. *)
Definition law_created_in_terms_at_uses : Prop :=
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (n : name) (k : flambda_kind) (definitions : list (use_id F * simple))
    (y : variable),
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    created_at_join F a created ->
    In (use, id) uses ->
    In (n, k, definitions) created ->
    In (id, Var y) definitions ->
    in_terms M use y.

(* The answer has no symbol that the fork does not have, and a variable
   may occur in terms under the answer exactly if it may under the fork:
   a variable that the join defines for itself may not. *)
Definition law_join_names : Prop :=
  forall (fork te' : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (a : analysis F),
    join_inputs_fit fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    no_new_symbol fork te'
    /\ forall x : variable, in_terms M te' x <-> in_terms M fork x.

(* What makes a use joinable with a fork, in any context: the fork has
   every symbol that the use has, and a name of the use that the fork
   has at a kind, the use has at that kind. *)
Definition law_joinable : Prop :=
  forall (fork use : tenv F) (context : join_context F),
    fits M fork ->
    fits M use ->
    no_new_symbol fork use ->
    (forall (n : name) (k : flambda_kind),
       knows M use n -> kind_in M fork n k -> kind_in M use n k) ->
    joinable M fork context use.

End Laws.

(* ======================================================================== *)
(* The laws, as records                                                     *)
(* ======================================================================== *)

(* A statement of Simplify's proofs takes the law that it needs, and not
   these records. THE RECORDS THAT A WITNESS IS ASKED FOR ARE THE
   GUARDED RECORDS, after these four. The laws of the values of the
   calls that go through the meet are in [first_slice] and
   [join_slice] in their domains only.
   THIS RECORD IS NOT THE CONTRACT. IT IS WHAT A CLIENT WITH A QUIET
   LOADER HAS: five of its laws are
   not laws of the compiler's library where types of another unit are
   loaded (B4's input, reached from a source). The contract is
   [guarded_first_slice]. A theorem that takes this record as a
   premise, and not [resolves_nothing], says nothing of the
   compiler. *)
Record first_slice (F : functions) (M : meaning F) : Prop := {
  slice_start : law_start F M;
  slice_create_returns : law_create_returns F;
  slice_unknown_returns : law_unknown_returns F;
  slice_create : law_create F M;
  slice_unknown : law_unknown F M;
  slice_bottom : law_bottom F M;
  slice_alias_type_of : law_alias_type_of F M;
  slice_this_tagged_immediate : law_this_tagged_immediate F M;
  slice_creators_usable : law_creators_usable F M;
  slice_kind : law_kind F M;
  slice_kind_determined : law_kind_determined F;
  slice_creators_kind : law_creators_kind F;
  slice_add_variable : law_add_variable F M;
  slice_mem : law_mem F M;
  slice_find : law_find F M;
  slice_find_fits : law_find_fits F M;
  slice_find_kind : law_find_kind F M;
  slice_type_simple_in_term : law_type_simple_in_term F M;
  slice_add_equation : law_add_equation F M;
  slice_add_equation_keeps : law_add_equation_keeps F M;
  slice_add_get_tag_relation_keeps : law_add_get_tag_relation_keeps F M;
  slice_add_is_int_relation_keeps : law_add_is_int_relation_keeps F M;
  slice_meet : law_meet F M;
  slice_meet_bottom : law_meet_bottom F M;
  slice_meet_keeps : law_meet_keeps F M;
  slice_prove_equals_tagged_immediates :
    law_prove_equals_tagged_immediates F M;
  slice_meet_equals_tagged_immediates :
    law_meet_equals_tagged_immediates F M;
  slice_these_tagged_immediates : law_these_tagged_immediates F M;
  slice_any_tagged_immediate : law_any_tagged_immediate F M;
  slice_these_naked_immediates : law_these_naked_immediates F M;
  slice_unknown_with_subkind : law_unknown_with_subkind F M;
  slice_more_creators_usable : law_more_creators_usable F M;
  slice_more_creators_kind : law_more_creators_kind F;
  slice_arity_of_list : law_arity_of_list F;
  slice_add_symbol_definition : law_add_symbol_definition F M;
  slice_machine_width : law_machine_width F M;
  slice_admits_valid_statics : law_admits_valid_statics F M;
  slice_in_terms_known : law_in_terms_known F M;
  slice_create_in_terms : law_create_in_terms F M;
  slice_add_variable_in_terms : law_add_variable_in_terms F M;
  slice_add_symbol_definition_in_terms :
    law_add_symbol_definition_in_terms F M;
  slice_add_equation_in_terms : law_add_equation_in_terms F M;
  slice_add_get_tag_relation_in_terms :
    law_add_get_tag_relation_in_terms F M;
  slice_add_is_int_relation_in_terms :
    law_add_is_int_relation_in_terms F M;
  slice_meet_in_terms : law_meet_in_terms F M;
  slice_type_simple_in_term_in_terms :
    law_type_simple_in_term_in_terms F M;
  slice_admits_extended : law_admits_extended F M;
  slice_stored_known : law_stored_known F M;
  slice_create_no_variable : law_create_no_variable F M;
  slice_add_variable_stores : law_add_variable_stores F M;
  slice_add_symbol_definition_stores :
    law_add_symbol_definition_stores F M;
  slice_add_env_extension_empty : law_add_env_extension_empty F M;
  slice_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  slice_this_naked_immediate : law_this_naked_immediate F;
  slice_add_variable_names : law_add_variable_names F M;
  slice_add_equation_symbols : law_add_equation_symbols F M;
  slice_add_get_tag_relation_symbols :
    law_add_get_tag_relation_symbols F M;
  slice_add_is_int_relation_symbols : law_add_is_int_relation_symbols F M;
  slice_meet_names : law_meet_names F M;
  slice_increment_scope : law_increment_scope F M;
  slice_bump_current_level_scope : law_bump_current_level_scope F M;
  slice_with_code_age_relation : law_with_code_age_relation F M;
  slice_add_definitions_of_params : law_add_definitions_of_params F;
  slice_find_params : law_find_params F;
  slice_add_env_extension : law_add_env_extension F M;
  slice_add_env_extension_keeps : law_add_env_extension_keeps F M;
  slice_get_canonical_simple : law_get_canonical_simple F M;
  slice_get_canonical_simple_in_terms :
    law_get_canonical_simple_in_terms F M;
  slice_in_terms_stored : law_in_terms_stored F M;
  slice_meet_of_alias : law_meet_of_alias F M;
  slice_meet_with_alias : law_meet_with_alias F M;
  slice_equal_forces : law_equal_forces F M;
  slice_alias_made : law_alias_made F M;
  slice_call_keeps_equal : law_call_keeps_equal F M;
  slice_new_variable_equation : law_new_variable_equation F M;
  slice_plain_mild : law_plain_mild F M;
  slice_plain_creators : law_plain_creators F M;
  slice_create_plain : law_create_plain F M;
  slice_plain_env_kept : law_plain_env_kept F M;
  slice_add_equation_plain : law_add_equation_plain F M;
  slice_meet_plain : law_meet_plain F M;
  slice_meet_binder_states_nothing : law_meet_binder_states_nothing F M;
  slice_untyped_equation : law_untyped_equation F M;
  slice_passed_over_made : law_passed_over_made F M;
  slice_call_keeps_passed_over : law_call_keeps_passed_over F M;
  slice_passed_over_not_answered : law_passed_over_not_answered F M;
  slice_meet_one_kind : law_meet_one_kind F M;
  slice_meet_ok_one_kind : law_meet_ok_one_kind F;
  slice_kind_returns : law_kind_returns F;
  slice_machine_width_returns : law_machine_width_returns F;
  slice_create_at : law_create_at F M;
  slice_create_at_width : law_create_at_width F;
  slice_untyped_alone : law_untyped_alone F M;
  slice_find_kind_stored : law_find_kind_stored F M;
  slice_meet_shape : law_meet_shape F;
  slice_tagged_immediate_alias_to : law_tagged_immediate_alias_to F M;
  slice_tagged_immediate_alias_to_kind :
    law_tagged_immediate_alias_to_kind F;
  slice_tagged_immediate_alias_to_usable :
    law_tagged_immediate_alias_to_usable F M;
  slice_tagged_immediate_alias_to_plain :
    law_tagged_immediate_alias_to_plain F M;
  slice_tag_immediate : law_tag_immediate F M;
  slice_tag_immediate_kind : law_tag_immediate_kind F;
  slice_tag_immediate_usable : law_tag_immediate_usable F M;
  slice_tag_immediate_plain : law_tag_immediate_plain F M;
  slice_agree_quiet : law_agree_quiet F M
}.

(* The laws of the join.
   THIS RECORD IS NOT THE CONTRACT. IT IS WHAT A CLIENT WITH A QUIET
   LOADER HAS: [law_join_keeps] is
   not shown to be a law of the compiler's library where types of
   another unit are loaded (B4's input, reached from a source). The contract is
   [guarded_join_slice]. A theorem that takes this record as a
   premise, and not [resolves_nothing], says nothing of the
   compiler. *)
Record join_slice (F : functions) (M : meaning F) : Prop := {
  slice_join_answers_analysis : law_join_answers_analysis F;
  slice_join : law_join F M;
  slice_join_keeps : law_join_keeps F M;
  slice_created_defined_at_uses : law_created_defined_at_uses F M;
  slice_created_in_terms_at_uses : law_created_in_terms_at_uses F M;
  slice_join_names : law_join_names F M;
  slice_joinable : law_joinable F M;
  slice_kept_defined_at_one_use : law_kept_defined_at_one_use F M;
  slice_one_use_reports_nothing : law_one_use_reports_nothing F;
  slice_join_one_use_variables : law_join_one_use_variables F M;
  slice_join_one_use_plain : law_join_one_use_plain F M
}.

(* The laws with no domain, and the laws of the values of the two
   relations. They are true of the model's witness. *)
(* CR mshinwell: The compiler's n-way meet does not have these laws: it
   drops a case that holds the value where it joins, inside, the
   environments of two cases
   (overnight-8dec/stream-b/b3/CARRIED-ON-THE-COMPILER-1.md). No
   statement about the compiler may take a law of this record before
   that meet is mended. *)
Record unrestricted_slice (F : functions) (M : meaning F) : Prop := {
  unrestricted_add_equation : law_add_equation_unrestricted F M;
  unrestricted_meet : law_meet_unrestricted F M;
  unrestricted_meet_bottom : law_meet_bottom_unrestricted F M;
  unrestricted_add_env_extension : law_add_env_extension_unrestricted F M;
  unrestricted_join : law_join_unrestricted F M;
  unrestricted_add_get_tag_relation : law_add_get_tag_relation F M;
  unrestricted_add_is_int_relation : law_add_is_int_relation F M
}.

(* ======================================================================== *)
(* The resolver of an environment                                           *)
(* ======================================================================== *)

(* What the laws of the resolver say of an environment. It is a record
   of its own: a witness that does not give [quiet_slice] owes no field
   of it. *)
Record resolver_meaning (F : functions) : Type := {
  (* The resolver that the environment holds answers no TYPE for a
     name of another unit. It may answer an environment for a unit:
     the loader of the compiler answers, for the unit of the predefined
     exceptions, an environment that has no type for any name. *)
  quiet : tenv F -> Prop
}.

Arguments quiet {F} r te.

Section Resolver_laws.

Variable F : functions.
Variable M : meaning F.
Variable R : resolver_meaning F.

(* The first environment is quiet, where the library was given a
   resolver that answers no type for a name of another unit. *)
Definition law_create_quiet : Prop :=
  resolves_nothing M -> forall te : tenv F, create F te -> quiet R te.

(* A call of [call_step] answers an environment with the resolver of
   its argument; for a join, of the fork. For the compiler, by a
   reading (tmp/PLAN/rearr/types-contract/resolver-read-1/
   RESOLVER-READ-1.md, section 3; not proved): the resolver is written
   in the record of [create] only (types/env/typing_env.ml, lines 106
   to 120 and 346 to 360); every other environment is a copy that
   keeps it, and the meet and the join create none. THE LAW KEEPS
   [quiet] AND NOTHING ELSE: it does not say that the answer holds the
   resolver of its argument. A client that needs that owes it by
   another way. *)
Definition law_call_keeps_quiet : Prop :=
  forall te te' : tenv F,
    fits M te -> call_step F M te te' -> quiet R te -> quiet R te'.

(* So do the calls that answer the environment unchanged. *)
Definition law_increment_scope_quiet : Prop :=
  forall te te' : tenv F,
    increment_scope F te te' -> quiet R te -> quiet R te'.

Definition law_bump_current_level_scope_quiet : Prop :=
  forall te te' : tenv F,
    bump_current_level_scope F te te' -> quiet R te -> quiet R te'.

Definition law_with_code_age_relation_quiet : Prop :=
  forall (te te' : tenv F) (ages : code_ages F),
    with_code_age_relation F te ages te' -> quiet R te -> quiet R te'.

(* [law_find_kind], with the premise of the environment in place of
   the premise of the witness. *)
Definition law_find_kind_quiet : Prop :=
  forall (te : tenv F) (n : name) (k : flambda_kind) (t : ty F),
    quiet R te ->
    find F te n (Some k) t -> kind F t k /\ kind_in M te n k.

End Resolver_laws.

(* The laws of the resolver of an environment. *)
Record quiet_slice (F : functions) (M : meaning F) (R : resolver_meaning F)
    : Prop := {
  quiet_create : law_create_quiet F M R;
  quiet_call_keeps : law_call_keeps_quiet F M R;
  quiet_increment_scope : law_increment_scope_quiet F R;
  quiet_bump_current_level_scope : law_bump_current_level_scope_quiet F R;
  quiet_with_code_age_relation : law_with_code_age_relation_quiet F R;
  quiet_find_kind : law_find_kind_quiet F M R
}.

(* The laws of the functions that Simplify calls for the first class of
   terms of its first theorem, with the law of the start; and the laws
   of [meet_shape] and of [tagged_immediate_alias_to], for the [Let]
   of [%untag_imm], and of [tag_immediate], for the [Let] of
   [%tag_imm].
   THIS RECORD IS NOT THE CONTRACT. IT IS WHAT A CLIENT WITH A QUIET
   LOADER HAS: two of its laws are
   not laws of the compiler's library where types of another unit are
   loaded (B4's input, reached from a source). The contract is
   [guarded_first_class_slice]. A theorem that takes this record as a
   premise, and not [resolves_nothing], says nothing of the
   compiler. *)
Record first_class_slice (F : functions) (M : meaning F) : Prop := {
  class_start : law_start F M;
  class_create_returns : law_create_returns F;
  class_create : law_create F M;
  class_bottom : law_bottom F M;
  class_alias_type_of : law_alias_type_of F M;
  class_these_tagged_immediates : law_these_tagged_immediates F M;
  class_any_tagged_immediate : law_any_tagged_immediate F M;
  class_these_naked_immediates : law_these_naked_immediates F M;
  class_unknown_with_subkind : law_unknown_with_subkind F M;
  class_creators_usable : law_creators_usable F M;
  class_more_creators_usable : law_more_creators_usable F M;
  class_kind : law_kind F M;
  class_kind_determined : law_kind_determined F;
  class_creators_kind : law_creators_kind F;
  class_more_creators_kind : law_more_creators_kind F;
  class_arity_of_list : law_arity_of_list F;
  class_add_variable : law_add_variable F M;
  class_add_symbol_definition : law_add_symbol_definition F M;
  class_machine_width : law_machine_width F M;
  class_find_kind : law_find_kind F M;
  class_type_simple_in_term : law_type_simple_in_term F M;
  class_add_equation : law_add_equation F M;
  class_add_equation_keeps : law_add_equation_keeps F M;
  class_meet : law_meet F M;
  class_meet_bottom : law_meet_bottom F M;
  class_meet_keeps : law_meet_keeps F M;
  class_meet_equals_tagged_immediates :
    law_meet_equals_tagged_immediates F M;
  class_admits_valid_statics : law_admits_valid_statics F M;
  class_in_terms_known : law_in_terms_known F M;
  class_create_in_terms : law_create_in_terms F M;
  class_add_variable_in_terms : law_add_variable_in_terms F M;
  class_add_symbol_definition_in_terms :
    law_add_symbol_definition_in_terms F M;
  class_add_equation_in_terms : law_add_equation_in_terms F M;
  class_meet_in_terms : law_meet_in_terms F M;
  class_type_simple_in_term_in_terms :
    law_type_simple_in_term_in_terms F M;
  class_new_variable_equation : law_new_variable_equation F M;
  class_plain_mild : law_plain_mild F M;
  class_plain_creators : law_plain_creators F M;
  class_create_plain : law_create_plain F M;
  class_plain_env_kept : law_plain_env_kept F M;
  class_add_equation_plain : law_add_equation_plain F M;
  class_meet_plain : law_meet_plain F M;
  class_meet_binder_states_nothing : law_meet_binder_states_nothing F M;
  class_untyped_equation : law_untyped_equation F M;
  class_passed_over_made : law_passed_over_made F M;
  class_call_keeps_passed_over : law_call_keeps_passed_over F M;
  class_passed_over_not_answered : law_passed_over_not_answered F M;
  class_meet_one_kind : law_meet_one_kind F M;
  class_meet_ok_one_kind : law_meet_ok_one_kind F;
  class_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  class_kind_returns : law_kind_returns F;
  class_machine_width_returns : law_machine_width_returns F;
  class_create_at : law_create_at F M;
  class_create_at_width : law_create_at_width F;
  class_find_kind_stored : law_find_kind_stored F M;
  class_in_terms_stored : law_in_terms_stored F M;
  class_meet_shape : law_meet_shape F;
  class_tagged_immediate_alias_to : law_tagged_immediate_alias_to F M;
  class_tagged_immediate_alias_to_kind :
    law_tagged_immediate_alias_to_kind F;
  class_tagged_immediate_alias_to_usable :
    law_tagged_immediate_alias_to_usable F M;
  class_tagged_immediate_alias_to_plain :
    law_tagged_immediate_alias_to_plain F M;
  class_tag_immediate : law_tag_immediate F M;
  class_tag_immediate_kind : law_tag_immediate_kind F;
  class_tag_immediate_usable : law_tag_immediate_usable F M;
  class_tag_immediate_plain : law_tag_immediate_plain F M;
  class_agree_quiet : law_agree_quiet F M
}.

(* The laws of the first class, those of a continuation and its uses,
   and those of [unknown]: Simplify gives the type unknown to the
   result of [Opaque_identity] (simplify/simplify_unary_primitive.ml,
   lines 729 to 731).
   THIS RECORD IS NOT THE CONTRACT. IT IS WHAT A CLIENT WITH A QUIET
   LOADER HAS: four of its laws are
   not laws of the compiler's library where types of another unit are
   loaded (B4's input, reached from a source). The contract is
   [guarded_second_class_slice]. A theorem that takes this record as a
   premise, and not [resolves_nothing], says nothing of the
   compiler. *)
Record second_class_slice (F : functions) (M : meaning F) : Prop := {
  second_first_class : first_class_slice F M;
  second_admits_extended : law_admits_extended F M;
  second_stored_known : law_stored_known F M;
  second_create_no_variable : law_create_no_variable F M;
  second_add_variable_stores : law_add_variable_stores F M;
  second_add_symbol_definition_stores :
    law_add_symbol_definition_stores F M;
  second_add_env_extension_empty : law_add_env_extension_empty F M;
  second_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  second_this_naked_immediate : law_this_naked_immediate F;
  second_add_variable_names : law_add_variable_names F M;
  second_add_equation_symbols : law_add_equation_symbols F M;
  second_meet_names : law_meet_names F M;
  second_increment_scope : law_increment_scope F M;
  second_bump_current_level_scope : law_bump_current_level_scope F M;
  second_with_code_age_relation : law_with_code_age_relation F M;
  second_add_definitions_of_params : law_add_definitions_of_params F;
  second_find_params : law_find_params F;
  second_add_env_extension : law_add_env_extension F M;
  second_add_env_extension_keeps : law_add_env_extension_keeps F M;
  second_get_canonical_simple : law_get_canonical_simple F M;
  second_get_canonical_simple_in_terms :
    law_get_canonical_simple_in_terms F M;
  second_join_answers_analysis : law_join_answers_analysis F;
  second_join : law_join F M;
  second_join_keeps : law_join_keeps F M;
  second_created_defined_at_uses : law_created_defined_at_uses F M;
  second_created_in_terms_at_uses : law_created_in_terms_at_uses F M;
  second_join_names : law_join_names F M;
  second_joinable : law_joinable F M;
  second_kept_defined_at_one_use : law_kept_defined_at_one_use F M;
  second_in_terms_stored : law_in_terms_stored F M;
  second_unknown_returns : law_unknown_returns F;
  second_unknown : law_unknown F M;
  second_one_use_reports_nothing : law_one_use_reports_nothing F;
  second_meet_of_alias : law_meet_of_alias F M;
  second_meet_with_alias : law_meet_with_alias F M;
  second_equal_forces : law_equal_forces F M;
  second_alias_made : law_alias_made F M;
  second_call_keeps_equal : law_call_keeps_equal F M;
  second_join_one_use_variables : law_join_one_use_variables F M;
  second_join_one_use_plain : law_join_one_use_plain F M;
  second_untyped_alone : law_untyped_alone F M
}.

(* ======================================================================== *)
(* The contract: the guarded records                                        *)
(* ======================================================================== *)

(* THE CONTRACT. Each record has the laws of its record above, field
   for field, with the six statements that are false of the compiler
   where the loader answers types replaced by the six laws
   [law_guarded_...]. [guarded_first_slice] has five of them,
   [guarded_join_slice] one ([law_guarded_join_keeps]),
   [guarded_first_class_slice] two (the equation and the meet), and
   [guarded_second_class_slice] those two and two more (the extension
   and the join). The records of the range have none of the six. *)
Record guarded_first_slice (F : functions) (M : meaning F) : Prop := {
  guarded_slice_start : law_start F M;
  guarded_slice_create_returns : law_create_returns F;
  guarded_slice_unknown_returns : law_unknown_returns F;
  guarded_slice_create : law_create F M;
  guarded_slice_unknown : law_unknown F M;
  guarded_slice_bottom : law_bottom F M;
  guarded_slice_alias_type_of : law_alias_type_of F M;
  guarded_slice_this_tagged_immediate : law_this_tagged_immediate F M;
  guarded_slice_creators_usable : law_creators_usable F M;
  guarded_slice_kind : law_kind F M;
  guarded_slice_kind_determined : law_kind_determined F;
  guarded_slice_creators_kind : law_creators_kind F;
  guarded_slice_add_variable : law_add_variable F M;
  guarded_slice_mem : law_mem F M;
  guarded_slice_find : law_find F M;
  guarded_slice_find_fits : law_find_fits F M;
  guarded_slice_find_kind : law_find_kind F M;
  guarded_slice_type_simple_in_term : law_type_simple_in_term F M;
  guarded_slice_add_equation : law_add_equation F M;
  guarded_slice_add_equation_keeps : law_guarded_add_equation_keeps F M;
  guarded_slice_add_get_tag_relation_keeps :
    law_guarded_add_get_tag_relation_keeps F M;
  guarded_slice_add_is_int_relation_keeps :
    law_guarded_add_is_int_relation_keeps F M;
  guarded_slice_meet : law_meet F M;
  guarded_slice_meet_bottom : law_meet_bottom F M;
  guarded_slice_meet_keeps : law_guarded_meet_keeps F M;
  guarded_slice_prove_equals_tagged_immediates :
    law_prove_equals_tagged_immediates F M;
  guarded_slice_meet_equals_tagged_immediates :
    law_meet_equals_tagged_immediates F M;
  guarded_slice_these_tagged_immediates : law_these_tagged_immediates F M;
  guarded_slice_any_tagged_immediate : law_any_tagged_immediate F M;
  guarded_slice_these_naked_immediates : law_these_naked_immediates F M;
  guarded_slice_unknown_with_subkind : law_unknown_with_subkind F M;
  guarded_slice_more_creators_usable : law_more_creators_usable F M;
  guarded_slice_more_creators_kind : law_more_creators_kind F;
  guarded_slice_arity_of_list : law_arity_of_list F;
  guarded_slice_add_symbol_definition : law_add_symbol_definition F M;
  guarded_slice_machine_width : law_machine_width F M;
  guarded_slice_admits_valid_statics : law_admits_valid_statics F M;
  guarded_slice_in_terms_known : law_in_terms_known F M;
  guarded_slice_create_in_terms : law_create_in_terms F M;
  guarded_slice_add_variable_in_terms : law_add_variable_in_terms F M;
  guarded_slice_add_symbol_definition_in_terms :
    law_add_symbol_definition_in_terms F M;
  guarded_slice_add_equation_in_terms : law_add_equation_in_terms F M;
  guarded_slice_add_get_tag_relation_in_terms :
    law_add_get_tag_relation_in_terms F M;
  guarded_slice_add_is_int_relation_in_terms :
    law_add_is_int_relation_in_terms F M;
  guarded_slice_meet_in_terms : law_meet_in_terms F M;
  guarded_slice_type_simple_in_term_in_terms :
    law_type_simple_in_term_in_terms F M;
  guarded_slice_admits_extended : law_admits_extended F M;
  guarded_slice_stored_known : law_stored_known F M;
  guarded_slice_create_no_variable : law_create_no_variable F M;
  guarded_slice_add_variable_stores : law_add_variable_stores F M;
  guarded_slice_add_symbol_definition_stores :
    law_add_symbol_definition_stores F M;
  guarded_slice_add_env_extension_empty : law_add_env_extension_empty F M;
  guarded_slice_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  guarded_slice_this_naked_immediate : law_this_naked_immediate F;
  guarded_slice_add_variable_names : law_add_variable_names F M;
  guarded_slice_add_equation_symbols : law_add_equation_symbols F M;
  guarded_slice_add_get_tag_relation_symbols :
    law_add_get_tag_relation_symbols F M;
  guarded_slice_add_is_int_relation_symbols :
    law_add_is_int_relation_symbols F M;
  guarded_slice_meet_names : law_meet_names F M;
  guarded_slice_increment_scope : law_increment_scope F M;
  guarded_slice_bump_current_level_scope : law_bump_current_level_scope F M;
  guarded_slice_with_code_age_relation : law_with_code_age_relation F M;
  guarded_slice_add_definitions_of_params : law_add_definitions_of_params F;
  guarded_slice_find_params : law_find_params F;
  guarded_slice_add_env_extension : law_add_env_extension F M;
  guarded_slice_add_env_extension_keeps :
    law_guarded_add_env_extension_keeps F M;
  guarded_slice_get_canonical_simple : law_get_canonical_simple F M;
  guarded_slice_get_canonical_simple_in_terms :
    law_get_canonical_simple_in_terms F M;
  guarded_slice_in_terms_stored : law_in_terms_stored F M;
  guarded_slice_meet_of_alias : law_meet_of_alias F M;
  guarded_slice_meet_with_alias : law_meet_with_alias F M;
  guarded_slice_equal_forces : law_equal_forces F M;
  guarded_slice_alias_made : law_alias_made F M;
  guarded_slice_call_keeps_equal : law_call_keeps_equal F M;
  guarded_slice_new_variable_equation : law_new_variable_equation F M;
  guarded_slice_plain_mild : law_plain_mild F M;
  guarded_slice_plain_creators : law_plain_creators F M;
  guarded_slice_create_plain : law_create_plain F M;
  guarded_slice_plain_env_kept : law_plain_env_kept F M;
  guarded_slice_add_equation_plain : law_add_equation_plain F M;
  guarded_slice_meet_plain : law_meet_plain F M;
  guarded_slice_meet_binder_states_nothing : law_meet_binder_states_nothing F M;
  guarded_slice_untyped_equation : law_untyped_equation F M;
  guarded_slice_passed_over_made : law_passed_over_made F M;
  guarded_slice_call_keeps_passed_over : law_call_keeps_passed_over F M;
  guarded_slice_passed_over_not_answered : law_passed_over_not_answered F M;
  guarded_slice_meet_one_kind : law_meet_one_kind F M;
  guarded_slice_meet_ok_one_kind : law_meet_ok_one_kind F;
  guarded_slice_kind_returns : law_kind_returns F;
  guarded_slice_machine_width_returns : law_machine_width_returns F;
  guarded_slice_create_at : law_create_at F M;
  guarded_slice_create_at_width : law_create_at_width F;
  guarded_slice_untyped_alone : law_untyped_alone F M;
  guarded_slice_find_kind_stored : law_find_kind_stored F M;
  guarded_slice_meet_shape : law_meet_shape F;
  guarded_slice_tagged_immediate_alias_to : law_tagged_immediate_alias_to F M;
  guarded_slice_tagged_immediate_alias_to_kind :
    law_tagged_immediate_alias_to_kind F;
  guarded_slice_tagged_immediate_alias_to_usable :
    law_tagged_immediate_alias_to_usable F M;
  guarded_slice_tagged_immediate_alias_to_plain :
    law_tagged_immediate_alias_to_plain F M;
  guarded_slice_tag_immediate : law_tag_immediate F M;
  guarded_slice_tag_immediate_kind : law_tag_immediate_kind F;
  guarded_slice_tag_immediate_usable : law_tag_immediate_usable F M;
  guarded_slice_tag_immediate_plain : law_tag_immediate_plain F M;
  guarded_slice_agree_quiet : law_agree_quiet F M
}.

Record guarded_join_slice (F : functions) (M : meaning F) : Prop := {
  guarded_slice_join_answers_analysis : law_join_answers_analysis F;
  guarded_slice_join : law_join F M;
  guarded_slice_join_keeps : law_guarded_join_keeps F M;
  guarded_slice_created_defined_at_uses : law_created_defined_at_uses F M;
  guarded_slice_created_in_terms_at_uses : law_created_in_terms_at_uses F M;
  guarded_slice_join_names : law_join_names F M;
  guarded_slice_joinable : law_joinable F M;
  guarded_slice_kept_defined_at_one_use : law_kept_defined_at_one_use F M;
  guarded_slice_one_use_reports_nothing : law_one_use_reports_nothing F;
  guarded_slice_join_one_use_variables : law_join_one_use_variables F M;
  guarded_slice_join_one_use_plain : law_join_one_use_plain F M
}.

Record guarded_first_class_slice (F : functions) (M : meaning F) : Prop := {
  guarded_class_start : law_start F M;
  guarded_class_create_returns : law_create_returns F;
  guarded_class_create : law_create F M;
  guarded_class_bottom : law_bottom F M;
  guarded_class_alias_type_of : law_alias_type_of F M;
  guarded_class_these_tagged_immediates : law_these_tagged_immediates F M;
  guarded_class_any_tagged_immediate : law_any_tagged_immediate F M;
  guarded_class_these_naked_immediates : law_these_naked_immediates F M;
  guarded_class_unknown_with_subkind : law_unknown_with_subkind F M;
  guarded_class_creators_usable : law_creators_usable F M;
  guarded_class_more_creators_usable : law_more_creators_usable F M;
  guarded_class_kind : law_kind F M;
  guarded_class_kind_determined : law_kind_determined F;
  guarded_class_creators_kind : law_creators_kind F;
  guarded_class_more_creators_kind : law_more_creators_kind F;
  guarded_class_arity_of_list : law_arity_of_list F;
  guarded_class_add_variable : law_add_variable F M;
  guarded_class_add_symbol_definition : law_add_symbol_definition F M;
  guarded_class_machine_width : law_machine_width F M;
  guarded_class_find_kind : law_find_kind F M;
  guarded_class_type_simple_in_term : law_type_simple_in_term F M;
  guarded_class_add_equation : law_add_equation F M;
  guarded_class_add_equation_keeps : law_guarded_add_equation_keeps F M;
  guarded_class_meet : law_meet F M;
  guarded_class_meet_bottom : law_meet_bottom F M;
  guarded_class_meet_keeps : law_guarded_meet_keeps F M;
  guarded_class_meet_equals_tagged_immediates :
    law_meet_equals_tagged_immediates F M;
  guarded_class_admits_valid_statics : law_admits_valid_statics F M;
  guarded_class_in_terms_known : law_in_terms_known F M;
  guarded_class_create_in_terms : law_create_in_terms F M;
  guarded_class_add_variable_in_terms : law_add_variable_in_terms F M;
  guarded_class_add_symbol_definition_in_terms :
    law_add_symbol_definition_in_terms F M;
  guarded_class_add_equation_in_terms : law_add_equation_in_terms F M;
  guarded_class_meet_in_terms : law_meet_in_terms F M;
  guarded_class_type_simple_in_term_in_terms :
    law_type_simple_in_term_in_terms F M;
  guarded_class_new_variable_equation : law_new_variable_equation F M;
  guarded_class_plain_mild : law_plain_mild F M;
  guarded_class_plain_creators : law_plain_creators F M;
  guarded_class_create_plain : law_create_plain F M;
  guarded_class_plain_env_kept : law_plain_env_kept F M;
  guarded_class_add_equation_plain : law_add_equation_plain F M;
  guarded_class_meet_plain : law_meet_plain F M;
  guarded_class_meet_binder_states_nothing : law_meet_binder_states_nothing F M;
  guarded_class_untyped_equation : law_untyped_equation F M;
  guarded_class_passed_over_made : law_passed_over_made F M;
  guarded_class_call_keeps_passed_over : law_call_keeps_passed_over F M;
  guarded_class_passed_over_not_answered : law_passed_over_not_answered F M;
  guarded_class_meet_one_kind : law_meet_one_kind F M;
  guarded_class_meet_ok_one_kind : law_meet_ok_one_kind F;
  guarded_class_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  guarded_class_kind_returns : law_kind_returns F;
  guarded_class_machine_width_returns : law_machine_width_returns F;
  guarded_class_create_at : law_create_at F M;
  guarded_class_create_at_width : law_create_at_width F;
  guarded_class_find_kind_stored : law_find_kind_stored F M;
  guarded_class_in_terms_stored : law_in_terms_stored F M;
  guarded_class_meet_shape : law_meet_shape F;
  guarded_class_tagged_immediate_alias_to : law_tagged_immediate_alias_to F M;
  guarded_class_tagged_immediate_alias_to_kind :
    law_tagged_immediate_alias_to_kind F;
  guarded_class_tagged_immediate_alias_to_usable :
    law_tagged_immediate_alias_to_usable F M;
  guarded_class_tagged_immediate_alias_to_plain :
    law_tagged_immediate_alias_to_plain F M;
  guarded_class_tag_immediate : law_tag_immediate F M;
  guarded_class_tag_immediate_kind : law_tag_immediate_kind F;
  guarded_class_tag_immediate_usable : law_tag_immediate_usable F M;
  guarded_class_tag_immediate_plain : law_tag_immediate_plain F M;
  guarded_class_agree_quiet : law_agree_quiet F M
}.

Record guarded_second_class_slice (F : functions) (M : meaning F) : Prop := {
  guarded_second_first_class : guarded_first_class_slice F M;
  guarded_second_admits_extended : law_admits_extended F M;
  guarded_second_stored_known : law_stored_known F M;
  guarded_second_create_no_variable : law_create_no_variable F M;
  guarded_second_add_variable_stores : law_add_variable_stores F M;
  guarded_second_add_symbol_definition_stores :
    law_add_symbol_definition_stores F M;
  guarded_second_add_env_extension_empty : law_add_env_extension_empty F M;
  guarded_second_type_simple_in_term_alias : law_type_simple_in_term_alias F M;
  guarded_second_this_naked_immediate : law_this_naked_immediate F;
  guarded_second_add_variable_names : law_add_variable_names F M;
  guarded_second_add_equation_symbols : law_add_equation_symbols F M;
  guarded_second_meet_names : law_meet_names F M;
  guarded_second_increment_scope : law_increment_scope F M;
  guarded_second_bump_current_level_scope : law_bump_current_level_scope F M;
  guarded_second_with_code_age_relation : law_with_code_age_relation F M;
  guarded_second_add_definitions_of_params : law_add_definitions_of_params F;
  guarded_second_find_params : law_find_params F;
  guarded_second_add_env_extension : law_add_env_extension F M;
  guarded_second_add_env_extension_keeps :
    law_guarded_add_env_extension_keeps F M;
  guarded_second_get_canonical_simple : law_get_canonical_simple F M;
  guarded_second_get_canonical_simple_in_terms :
    law_get_canonical_simple_in_terms F M;
  guarded_second_join_answers_analysis : law_join_answers_analysis F;
  guarded_second_join : law_join F M;
  guarded_second_join_keeps : law_guarded_join_keeps F M;
  guarded_second_created_defined_at_uses : law_created_defined_at_uses F M;
  guarded_second_created_in_terms_at_uses : law_created_in_terms_at_uses F M;
  guarded_second_join_names : law_join_names F M;
  guarded_second_joinable : law_joinable F M;
  guarded_second_kept_defined_at_one_use : law_kept_defined_at_one_use F M;
  guarded_second_in_terms_stored : law_in_terms_stored F M;
  guarded_second_unknown_returns : law_unknown_returns F;
  guarded_second_unknown : law_unknown F M;
  guarded_second_one_use_reports_nothing : law_one_use_reports_nothing F;
  guarded_second_meet_of_alias : law_meet_of_alias F M;
  guarded_second_meet_with_alias : law_meet_with_alias F M;
  guarded_second_equal_forces : law_equal_forces F M;
  guarded_second_alias_made : law_alias_made F M;
  guarded_second_call_keeps_equal : law_call_keeps_equal F M;
  guarded_second_join_one_use_variables : law_join_one_use_variables F M;
  guarded_second_join_one_use_plain : law_join_one_use_plain F M;
  guarded_second_untyped_alone : law_untyped_alone F M
}.

(* A witness of the laws as a client with a quiet loader has them: an
   implementation, with a meaning of its graph that has the records of
   the drafts before. THIS IS NOT A WITNESS OF THE CONTRACT; that is
   [guarded_witness], below. The compiler's library is not such a
   witness where types of another unit are loaded (B4's input, reached
   from a source). *)
Definition witness {C : calls} (I : implementation C) : Prop :=
  exists M : meaning (graph I),
    first_slice (graph I) M /\ join_slice (graph I) M.

(* A witness that has the laws with no domain besides. *)
Definition unrestricted_witness {C : calls} (I : implementation C) : Prop :=
  exists M : meaning (graph I),
    first_slice (graph I) M
    /\ join_slice (graph I) M
    /\ unrestricted_slice (graph I) M.

Lemma unrestricted_witness_is_a_witness {C : calls} (I : implementation C) :
  unrestricted_witness I -> witness I.
Proof.
  intros (M & Hfirst & Hjoin & _). exists M. exact (conj Hfirst Hjoin).
Qed.

(* Each law in a domain follows from the law with no domain. *)
Lemma add_equation_of_unrestricted (F : functions) (M : meaning F) :
  law_add_equation_unrestricted F M -> law_add_equation F M.
Proof.
  intros Hlaw te te' n t statics valuation v Hfits _.
  exact (Hlaw te te' n t statics valuation v Hfits).
Qed.

Lemma meet_of_unrestricted (F : functions) (M : meaning F) :
  law_meet_unrestricted F M -> law_meet F M.
Proof.
  intros Hlaw te t1 t2 answer statics valuation v Hfits _.
  exact (Hlaw te t1 t2 answer statics valuation v Hfits).
Qed.

Lemma meet_bottom_of_unrestricted (F : functions) (M : meaning F) :
  law_meet_bottom_unrestricted F M -> law_meet_bottom F M.
Proof.
  intros Hlaw te t1 t2 statics valuation v Hfits _.
  exact (Hlaw te t1 t2 statics valuation v Hfits).
Qed.

Lemma add_env_extension_of_unrestricted (F : functions) (M : meaning F) :
  law_add_env_extension_unrestricted F M -> law_add_env_extension F M.
Proof.
  intros Hlaw te te' equations statics valuation Hfits _.
  exact (Hlaw te te' equations statics valuation Hfits).
Qed.

Lemma join_of_unrestricted (F : functions) (M : meaning F) :
  law_join_unrestricted F M -> law_join F M.
Proof.
  intros Hlaw fork te' use context uses id a created statics valuation Hfit
    _.
  exact (Hlaw fork te' use context uses id a created statics valuation
           Hfit).
Qed.

(* The law of an extension in its domain follows from the law of the
   extension with no equation. *)
Lemma add_env_extension_of_empty (F : functions) (M : meaning F) :
  law_add_env_extension_empty F M -> law_add_env_extension F M.
Proof.
  intros Hempty te te' equations statics valuation Hfits Hdomain _ _
    Hadmits Hcall.
  unfold extension_in_domain in Hdomain. subst equations.
  destruct (Hempty te te' Hfits Hcall)
    as (_ & _ & _ & _ & _ & Hsame & Hstores & _).
  exists valuation.
  split; [ intros x _; reflexivity | ].
  split; [ exact (proj2 (Hsame statics valuation) Hadmits) | ].
  intros (Hvalues & Hblocks). split.
  - intros x Hx. exact (Hvalues x (proj1 (Hstores x) Hx)).
  - intros s w tag fields Hstored.
    apply (Hblocks s w tag fields).
    intros x Hs. exact (proj1 (Hstores x) (Hstored x Hs)).
Qed.

(* The laws of the first class are laws of the first record. *)
Lemma first_class_of_first_slice (F : functions) (M : meaning F) :
  first_slice F M -> first_class_slice F M.
Proof.
  intros Hslice. constructor; apply Hslice.
Qed.

(* A witness has the laws of the first class. *)
Lemma witness_has_the_first_class {C : calls} (I : implementation C) :
  witness I -> exists M : meaning (graph I), first_class_slice (graph I) M.
Proof.
  intros (M & Hfirst & _). exists M.
  exact (first_class_of_first_slice (graph I) M Hfirst).
Qed.

(* The laws of the second class are laws of the two records. *)
Lemma second_class_of_slices (F : functions) (M : meaning F) :
  first_slice F M -> join_slice F M -> second_class_slice F M.
Proof.
  intros Hfirst Hjoin.
  constructor;
    first
      [ exact (first_class_of_first_slice F M Hfirst)
      | apply Hfirst
      | apply Hjoin ].
Qed.

(* A witness has the laws of the second class. *)
Lemma witness_has_the_second_class {C : calls} (I : implementation C) :
  witness I -> exists M : meaning (graph I), second_class_slice (graph I) M.
Proof.
  intros (M & Hfirst & Hjoin). exists M.
  exact (second_class_of_slices (graph I) M Hfirst Hjoin).
Qed.

(* ----- The guarded records and the records of the drafts before. --------- *)

(* THE BRIDGE, FOR A CLIENT WITH A QUIET LOADER. Where the library was
   given a resolver that answers no type for a name of another unit,
   a guarded record gives its record of the drafts before, whole. A
   client applies it once, where it takes the record, and its proofs
   below use the laws as the drafts before state them. *)
Lemma first_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_first_slice F M -> first_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma join_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_join_slice F M -> join_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma first_class_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_first_class_slice F M -> first_class_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma second_class_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M ->
  guarded_second_class_slice F M ->
  second_class_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption
      | match goal with
        | H : guarded_first_class_slice F M |- _ =>
          exact (first_class_slice_of_guarded F M Hquiet H)
        end
      | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

(* THE OTHER WAY, with no premise: a record of the drafts before gives
   its guarded record. So a witness that has the laws with no premise
   on the resolver has the contract by one line for each record. *)
Lemma guarded_of_first_slice (F : functions) (M : meaning F) :
  first_slice F M -> guarded_first_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_join_slice (F : functions) (M : meaning F) :
  join_slice F M -> guarded_join_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_first_class_slice (F : functions) (M : meaning F) :
  first_class_slice F M -> guarded_first_class_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_second_class_slice (F : functions) (M : meaning F) :
  second_class_slice F M -> guarded_second_class_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor;
    first
      [ assumption
      | match goal with
        | H : first_class_slice F M |- _ =>
          exact (guarded_of_first_class_slice F M H)
        end
      | intros _; assumption ].
Qed.

(* The guarded laws of the first class are laws of the first guarded
   record, and those of the second class are laws of the two. *)
Lemma guarded_first_class_of_first_slice (F : functions) (M : meaning F) :
  guarded_first_slice F M -> guarded_first_class_slice F M.
Proof.
  intros Hslice. destruct Hslice. constructor; assumption.
Qed.

Lemma guarded_second_class_of_slices (F : functions) (M : meaning F) :
  guarded_first_slice F M ->
  guarded_join_slice F M ->
  guarded_second_class_slice F M.
Proof.
  intros Hfirst Hjoin.
  pose proof (guarded_first_class_of_first_slice F M Hfirst) as Hclass.
  destruct Hfirst, Hjoin. constructor; assumption.
Qed.

(* A WITNESS OF THE CONTRACT: an implementation, with a meaning of its
   graph that has the two guarded records. *)
Definition guarded_witness {C : calls} (I : implementation C) : Prop :=
  exists M : meaning (graph I),
    guarded_first_slice (graph I) M /\ guarded_join_slice (graph I) M.

(* A witness of the laws with no premise on the resolver is a witness
   of the contract. *)
Lemma witness_is_guarded {C : calls} (I : implementation C) :
  witness I -> guarded_witness I.
Proof.
  intros (M & Hfirst & Hjoin). exists M.
  exact (conj (guarded_of_first_slice (graph I) M Hfirst)
           (guarded_of_join_slice (graph I) M Hjoin)).
Qed.

(* A witness of the contract whose meaning has it that the resolver
   answers no type for a name of another unit is a witness of the laws
   as the drafts before state them. *)
Lemma witness_of_guarded {C : calls} (I : implementation C) :
  (exists M : meaning (graph I),
     resolves_nothing M
     /\ guarded_first_slice (graph I) M
     /\ guarded_join_slice (graph I) M) ->
  witness I.
Proof.
  intros (M & Hquiet & Hfirst & Hjoin). exists M.
  exact (conj (first_slice_of_guarded (graph I) M Hquiet Hfirst)
           (join_slice_of_guarded (graph I) M Hquiet Hjoin)).
Qed.

(* [law_meet_bottom] follows from [law_meet], and the same with no
   domain. *)
Lemma meet_bottom_of_meet (F : functions) (M : meaning F) :
  law_meet F M -> law_meet_bottom F M.
Proof.
  intros Hmeet te t1 t2 statics valuation v Hfits Hdomain Husable1 Husable2
    Hvalid Hadmits Hbottom [Hv1 Hv2].
  destruct (Hmeet te t1 t2 Bottom statics valuation v Hfits Hdomain Husable1
              Husable2 Hvalid Hadmits Hv1 Hv2 Hbottom)
    as (t & te' & valuation' & Hanswer & _).
  discriminate Hanswer.
Qed.

Lemma meet_bottom_of_meet_unrestricted (F : functions) (M : meaning F) :
  law_meet_unrestricted F M -> law_meet_bottom_unrestricted F M.
Proof.
  intros Hmeet te t1 t2 statics valuation v Hfits Husable1 Husable2 Hvalid
    Hadmits Hbottom [Hv1 Hv2].
  destruct (Hmeet te t1 t2 Bottom statics valuation v Hfits Husable1
              Husable2 Hvalid Hadmits Hv1 Hv2 Hbottom)
    as (t & te' & valuation' & Hanswer & _).
  discriminate Hanswer.
Qed.

(* With [law_admits_valid_statics], the premise [statics_valid] of the
   law of an equation and of the law of the meet asks nothing more. *)
Lemma add_equation_of_admitted (F : functions) (M : meaning F) :
  law_admits_valid_statics F M ->
  law_add_equation F M ->
  forall (te te' : tenv F) (n : name) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    fits M te ->
    equation_in_domain F M te n t ->
    usable M statics valuation te t ->
    admits M statics valuation te ->
    value_of valuation n = Some v ->
    has_type M statics valuation v t ->
    add_equation F te n t te' ->
    exists valuation' : env,
      extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued F M statics valuation te ->
          valued F M statics valuation' te').
Proof.
  intros Hvalid Hadd te te' n t statics valuation v Hfits Hdomain Husable
    Hadmits Hvalue Hv Hcall.
  exact (Hadd te te' n t statics valuation v Hfits Hdomain Husable
           (Hvalid te statics valuation Hadmits) Hadmits Hvalue Hv Hcall).
Qed.

Lemma meet_of_admitted (F : functions) (M : meaning F) :
  law_admits_valid_statics F M ->
  law_meet F M ->
  forall (te : tenv F) (t1 t2 : ty F) (answer : or_bottom (ty F * tenv F))
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    meet_in_domain F M te t1 t2 ->
    usable M statics valuation te t1 ->
    usable M statics valuation te t2 ->
    admits M statics valuation te ->
    has_type M statics valuation v t1 ->
    has_type M statics valuation v t2 ->
    meet F te t1 t2 answer ->
    exists (t : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t, te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ has_type M statics valuation' v t
      /\ respected M statics valuation' t
      /\ (valued F M statics valuation te ->
          valued F M statics valuation' te').
Proof.
  intros Hvalid Hmeet te t1 t2 answer statics valuation v Hfits Hdomain
    Husable1 Husable2 Hadmits Hv1 Hv2 Hcall.
  exact (Hmeet te t1 t2 answer statics valuation v Hfits Hdomain Husable1
           Husable2 (Hvalid te statics valuation Hadmits) Hadmits Hv1 Hv2
           Hcall).
Qed.

(* What Simplify does at a [Let]: the variable is defined, and an
   equation is added on it. The variables that may occur in terms
   afterwards are the variable of the [Let] and those before. *)
Lemma let_step_in_terms (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_variable_in_terms F M ->
  law_add_equation_in_terms F M ->
  forall (te te1 te2 : tenv F) (x y : variable) (k : flambda_kind)
    (t : ty F),
    fits M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te1 ->
    type_fits M te1 t ->
    kind F t k ->
    add_equation F te1 (Name_var x) t te2 ->
    (in_terms M te2 y <-> y = x \/ in_terms M te y).
Proof.
  intros Hadd Hadd_terms Hequation te te1 te2 x y k t Hfits Hfresh Hte1 Ht
    Hk Hte2.
  destruct (Hadd te te1 x k empty_static_env [] (Value_const Null) Hfits
              Hfresh Hte1)
    as (Hfits1 & _ & Hkind1 & _).
  rewrite (Hequation te1 te2 (Name_var x) t k y Hfits1 Ht Hk Hkind1 Hte2).
  exact (Hadd_terms te te1 x y k Hfits Hte1).
Qed.

(* With [law_start] and [law_create], an environment that [create]
   returns admits the empty valuation under every valid static
   environment that agrees. *)
Lemma created_admits_the_start (F : functions) (M : meaning F) :
  law_start F M ->
  law_create F M ->
  forall (te : tenv F) (statics : static_env),
    create F te ->
    statics_valid statics ->
    agree M statics ->
    admits M statics [] te.
Proof.
  intros Hstart Hcreate te statics Hte Hvalid Hagree.
  destruct (Hcreate te Hte) as (_ & Hadmits & _).
  exact (Hadmits statics [] (Hstart statics Hvalid Hagree)).
Qed.

(* A witness admits something wherever a static environment agrees:
   there is an environment that [create] returns, and it admits the
   empty valuation. *)
Lemma something_is_admitted (F : functions) (M : meaning F) :
  first_slice F M ->
  forall statics : static_env,
    statics_valid statics ->
    agree M statics ->
    exists te : tenv F, create F te /\ admits M statics [] te.
Proof.
  intros Hslice statics Hvalid Hagree.
  destruct (slice_create_returns F M Hslice) as (te & Hte).
  exists te. split; [ exact Hte | ].
  exact (created_admits_the_start F M (slice_start F M Hslice)
           (slice_create F M Hslice) te statics Hte Hvalid Hagree).
Qed.

(* A witness has, for each value, a type that holds it and that may be
   given in a created environment. *)
Lemma some_type_holds_each_value (F : functions) (M : meaning F) :
  first_slice F M ->
  forall (statics : static_env) (valuation : env) (v : value),
    exists (te : tenv F) (t : ty F),
      create F te
      /\ usable M statics valuation te t
      /\ has_type M statics valuation v t.
Proof.
  intros Hslice statics valuation v.
  destruct (slice_create_returns F M Hslice) as (te & Hte).
  destruct (slice_unknown_returns F M Hslice (kind_of_value v))
    as (t & Ht).
  exists te, t. split; [ exact Hte | ].
  destruct (slice_create F M Hslice te Hte) as (Hfits & _).
  destruct (slice_creators_usable F M Hslice te statics valuation Hfits)
    as (Hu & _).
  split; [ exact (Hu (kind_of_value v) t Ht) | ].
  exact (proj2 (slice_unknown F M Hslice (kind_of_value v) t statics
                  valuation v Ht) eq_refl).
Qed.

(* With [law_creators_usable] and [law_unknown], an unknown type that a
   creator returns may be given in a created environment, and holds
   every value of its kind. *)
Lemma created_unknown_is_usable (F : functions) (M : meaning F) :
  law_create F M ->
  law_creators_usable F M ->
  law_unknown F M ->
  forall (te : tenv F) (k : flambda_kind) (t : ty F) (statics : static_env)
    (valuation : env) (v : value),
    create F te ->
    unknown F k t ->
    kind_of_value v = k ->
    usable M statics valuation te t /\ has_type M statics valuation v t.
Proof.
  intros Hcreate Husable Hunknown te k t statics valuation v Hte Ht Hk.
  destruct (Hcreate te Hte) as (Hfits & _).
  destruct (Husable te statics valuation Hfits) as (Hu & _).
  split; [ exact (Hu k t Ht) | ].
  exact (proj2 (Hunknown k t statics valuation v Ht) Hk).
Qed.

(* Two environments that have the invariant answer the same width.
   So a walk that replaces the typing environment by an answer of the
   library reads the same width before and after. The lemma is for two
   environments that have the invariant; it does not give the form of
   the numbers that an environment holds. *)
Lemma machine_width_kept (F : functions) (M : meaning F) :
  law_machine_width F M ->
  forall (te te' : tenv F) (w w' : width),
    fits M te ->
    fits M te' ->
    machine_width F te w ->
    machine_width F te' w' ->
    w = w'.
Proof.
  intros Hwidth te te' w w' Hfits Hfits' Hw Hw'.
  rewrite (Hwidth te w Hfits Hw). symmetry.
  exact (Hwidth te' w' Hfits' Hw').
Qed.

(* What Simplify does at a use of a continuation
   (simplify/env/continuation_uses_env.ml, lines 78 to 88), from the
   laws: the type of an argument, met with the type that the binder of
   the parameter gives at the width that the environment answers, loses
   no value of the kind that is of what the binder states, where the
   meet is in its domain. So the meet does not answer bottom where such
   a value has the type of the argument. *)
Lemma argument_met_with_binder_type (F : functions) (M : meaning F) :
  law_machine_width F M ->
  law_unknown_with_subkind F M ->
  law_more_creators_usable F M ->
  law_meet F M ->
  forall (te : tenv F) (w : width) (t binder_type : ty F) (k : flambda_kind)
    (ps : param_subkind) (answer : or_bottom (ty F * tenv F))
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    machine_width F te w ->
    unknown_with_subkind F w k ps binder_type ->
    meet_in_domain F M te t binder_type ->
    usable M statics valuation te t ->
    statics_valid statics ->
    admits M statics valuation te ->
    has_type M statics valuation v t ->
    kind_of_value v = k ->
    (k = Value -> value_at statics ps v = true) ->
    meet F te t binder_type answer ->
    exists (t' : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t', te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ has_type M statics valuation' v t'
      /\ respected M statics valuation' t'
      /\ (valued F M statics valuation te ->
          valued F M statics valuation' te').
Proof.
  intros Hwidth Hbinder Husable Hmeet te w t binder_type k ps answer statics
    valuation v Hfits Hw Hbinder_type Hdomain Ht Hvalid Hadmits Hv Hkind
    Hstated Hcall.
  rewrite (Hwidth te w Hfits Hw) in Hbinder_type.
  destruct (Husable te statics valuation Hfits) as (Hu & _).
  exact (Hmeet te t binder_type answer statics valuation v Hfits Hdomain Ht
           (Hu k ps binder_type Hbinder_type) Hvalid Hadmits Hv
           (Hbinder k ps binder_type statics valuation v Hbinder_type Hkind
              Hstated)
           Hcall).
Qed.

(* The same where the binder states nothing: the meet is in its domain,
   whatever the type of the argument and the environment are. *)
Lemma argument_met_with_binder_of_nothing (F : functions) (M : meaning F) :
  law_machine_width F M ->
  law_unknown_with_subkind F M ->
  law_more_creators_usable F M ->
  law_meet F M ->
  forall (te : tenv F) (w : width) (t binder_type : ty F) (k : flambda_kind)
    (ps : param_subkind) (answer : or_bottom (ty F * tenv F))
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    machine_width F te w ->
    unknown_with_subkind F w k ps binder_type ->
    states_nothing k ps ->
    usable M statics valuation te t ->
    statics_valid statics ->
    admits M statics valuation te ->
    has_type M statics valuation v t ->
    kind_of_value v = k ->
    (k = Value -> value_at statics ps v = true) ->
    meet F te t binder_type answer ->
    exists (t' : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t', te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ has_type M statics valuation' v t'
      /\ respected M statics valuation' t'
      /\ (valued F M statics valuation te ->
          valued F M statics valuation' te').
Proof.
  intros Hwidth Hbinder Husable Hmeet te w t binder_type k ps answer statics
    valuation v Hfits Hw Hbinder_type Hnothing.
  apply (argument_met_with_binder_type F M Hwidth Hbinder Husable Hmeet te w
           t binder_type k ps answer statics valuation v Hfits Hw
           Hbinder_type).
  right. right. exists w, k, ps. exact (conj Hnothing Hbinder_type).
Qed.

(* A join of one use brings in only variables of that use. *)
Lemma brought_in_known_of_one_use (F : functions) (M : meaning F)
    (fork te' use : tenv F) (id : use_id F) :
  brought_in_known F M fork te' use [(use, id)].
Proof.
  intros x _ _ (other & id' & [Heq | []] & Hknows).
  injection Heq as <- _. exact Hknows.
Qed.

(* Where the fork has every variable that a use has, the join brings
   no variable in. *)
Lemma brought_in_known_of_fork (F : functions) (M : meaning F)
    (fork te' use : tenv F) (uses : list (tenv F * use_id F)) :
  (forall (other : tenv F) (id : use_id F) (x : variable),
     In (other, id) uses -> stores M other x -> stores M fork x) ->
  brought_in_known F M fork te' use uses.
Proof.
  intros Hfork x _ Hnot (other & id & Hin & Hknows).
  exfalso. exact (Hnot (Hfork other id x Hin Hknows)).
Qed.

(* What Simplify does with the analysis, from the law of the join with
   no domain: at a use where a reported variable has a definition, the
   valuation extends to one that the answer admits and in which the
   variable holds the value of the argument that Simplify passes there.
   A join in the domain reports no variable
   ([law_one_use_reports_nothing]). *)
Lemma reported_variable_has_the_value_of_its_argument (F : functions)
    (M : meaning F) :
  law_join_unrestricted F M ->
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (n : name) (k : flambda_kind) (definitions : list (use_id F * simple))
    (s : simple) (v : value) (statics : static_env) (valuation : env),
    join_inputs_fit F M fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    kept_defined_at_uses F fork context uses a true ->
    created_at_join F a created ->
    In (use, id) uses ->
    brought_in_known F M fork te' use uses ->
    In (n, k, definitions) created ->
    In (id, s) definitions ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued F M statics valuation use ->
    valued F M statics valuation fork ->
    eval_simple valuation s = Some v ->
    exists valuation' : env,
      extended M use valuation valuation'
      /\ extended M fork valuation valuation'
      /\ admits M statics valuation' te'
      /\ value_of valuation' n = Some v.
Proof.
  intros Hjoin fork te' use context uses id a created n k definitions s v
    statics valuation Hfit Hcall Htest Hcreated Huse Hbrought Hn Hs Hvalid
    Hadmits Hfork Hvalued Hvalued_fork Heval.
  destruct (Hjoin fork te' use context uses id a created statics valuation
              Hfit Hcall Htest Hcreated Huse Hbrought Hvalid Hadmits Hfork
              Hvalued Hvalued_fork)
    as (valuation' & Hext_use & Hext & Hadm & _ & Hdefs).
  exists valuation'.
  split; [ exact Hext_use | ].
  split; [ exact Hext | ].
  split; [ exact Hadm | ].
  exact (Hdefs n k definitions s v Hn Hs Heval).
Qed.

(* The join of one use of a plain fork and a plain use that comes from
   the fork: the use has every variable that the join brought in, and
   the test of the analysis answers [true]. *)
Lemma join_of_one_use (F : functions) (M : meaning F) :
  law_join F M ->
  law_kept_defined_at_one_use F M ->
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (statics : static_env) (valuation : env),
    join_inputs_fit F M fork context [(use, id)] ->
    plain_env M fork ->
    plain_env M use ->
    use_of_fork F M fork use ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    created_at_join F a created ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued F M statics valuation use ->
    valued F M statics valuation fork ->
    exists valuation' : env,
      extended M use valuation valuation'
      /\ extended M fork valuation valuation'
      /\ admits M statics valuation' te'
      /\ valued F M statics valuation' te'
      /\ forall (n : name) (k : flambda_kind)
           (definitions : list (use_id F * simple)) (s : simple) (v : value),
           In (n, k, definitions) created ->
           In (id, s) definitions ->
           eval_simple valuation s = Some v ->
           value_of valuation' n = Some v.
Proof.
  intros Hjoin Htest fork te' use context id a created statics valuation
    Hfit Hplain_fork Hplain_use Hof Hcall Hcreated Hvalid Hadmits Hfork
    Hvalued Hvalued_fork.
  assert (Hdomain : join_in_domain F M fork [(use, id)]).
  { split; [ exact Hplain_fork | ].
    exists use, id.
    split; [ reflexivity | exact (conj Hplain_use Hof) ]. }
  exact (Hjoin fork te' use context [(use, id)] id a created statics
           valuation Hfit Hdomain Hcall
           (Htest fork te' use context id a Hfit Hcall) Hcreated
           (or_introl eq_refl)
           (brought_in_known_of_one_use F M fork te' use id) Hvalid Hadmits
           Hfork Hvalued Hvalued_fork).
Qed.

(* The join of one use, with what the folds report: nothing. So no
   extra parameter is to be made, and the environment of the handler is
   the answer of the join, which admits the valuation at the use. *)
Lemma join_of_one_use_reports_nothing (F : functions) (M : meaning F) :
  law_join F M ->
  law_kept_defined_at_one_use F M ->
  law_one_use_reports_nothing F ->
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (statics : static_env) (valuation : env),
    join_inputs_fit F M fork context [(use, id)] ->
    plain_env M fork ->
    plain_env M use ->
    use_of_fork F M fork use ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    created_at_join F a created ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued F M statics valuation use ->
    valued F M statics valuation fork ->
    created = []
    /\ exists valuation' : env,
         extended M use valuation valuation'
         /\ extended M fork valuation valuation'
         /\ admits M statics valuation' te'
         /\ valued F M statics valuation' te'.
Proof.
  intros Hjoin Htest Hnothing fork te' use context id a created statics
    valuation Hfit Hplain_fork Hplain_use Hof Hcall Hcreated Hvalid Hadmits
    Hfork Hvalued Hvalued_fork.
  split;
    [ exact (Hnothing fork te' use context id a created Hcall Hcreated) | ].
  destruct (join_of_one_use F M Hjoin Htest fork te' use context id a created
              statics valuation Hfit Hplain_fork Hplain_use Hof Hcall
              Hcreated Hvalid Hadmits Hfork Hvalued Hvalued_fork)
    as (valuation' & Hext_use & Hext & Hadm & Hvalued' & _).
  exists valuation'.
  split; [ exact Hext_use | ]. split; [ exact Hext | ].
  split; [ exact Hadm | exact Hvalued' ].
Qed.

(* A valuation that is valued gives a value to every variable that may
   occur in terms. *)
Lemma valued_in_terms (F : functions) (M : meaning F) :
  law_in_terms_stored F M ->
  forall (te : tenv F) (statics : static_env) (valuation : env)
    (x : variable),
    valued F M statics valuation te ->
    in_terms M te x ->
    exists v : value, lookup x valuation = Some v.
Proof.
  intros Hstored te statics valuation x (Hvalues & _) Hx.
  exact (Hvalues x (Hstored te x Hx)).
Qed.

(* The definition of a reported variable at a use has a value under a
   valuation that is valued in the use: a constant and a symbol have
   one under every valuation, and a variable may occur in terms
   there. *)
Lemma reported_argument_has_a_value (F : functions) (M : meaning F) :
  law_created_in_terms_at_uses F M ->
  law_in_terms_stored F M ->
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (n : name) (k : flambda_kind) (definitions : list (use_id F * simple))
    (s : simple) (statics : static_env) (valuation : env),
    join_inputs_fit F M fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    created_at_join F a created ->
    In (use, id) uses ->
    In (n, k, definitions) created ->
    In (id, s) definitions ->
    valued F M statics valuation use ->
    exists v : value, eval_simple valuation s = Some v.
Proof.
  intros Hin_terms Hstored fork te' use context uses id a created n k
    definitions s statics valuation Hfit Hcall Hcreated Huse Hn Hs Hvalued.
  destruct s as [y | sym | c].
  - exact (valued_in_terms F M Hstored use statics valuation y Hvalued
             (Hin_terms fork te' use context uses id a created n k
                definitions y Hfit Hcall Hcreated Huse Hn Hs)).
  - exists (Value_symbol sym). reflexivity.
  - exists (Value_const c). reflexivity.
Qed.

(* What Simplify does with the analysis, with no premise on the value
   of the argument, from the law of the join with no domain: at a use
   where a reported variable has a definition, the argument that
   Simplify passes there has a value, and the valuation extends to one
   that the answer admits, that is valued in the answer, and in which
   the variable holds that value. *)
Lemma reported_variable_holds_its_argument (F : functions) (M : meaning F) :
  law_join_unrestricted F M ->
  law_created_in_terms_at_uses F M ->
  law_in_terms_stored F M ->
  forall (fork te' use : tenv F) (context : join_context F)
    (uses : list (tenv F * use_id F)) (id : use_id F) (a : analysis F)
    (created : list (name * flambda_kind * list (use_id F * simple)))
    (n : name) (k : flambda_kind) (definitions : list (use_id F * simple))
    (s : simple) (statics : static_env) (valuation : env),
    join_inputs_fit F M fork context uses ->
    cut_and_n_way_join F fork context uses (te', Some a) ->
    kept_defined_at_uses F fork context uses a true ->
    created_at_join F a created ->
    In (use, id) uses ->
    brought_in_known F M fork te' use uses ->
    In (n, k, definitions) created ->
    In (id, s) definitions ->
    statics_valid statics ->
    admits M statics valuation use ->
    admits M statics valuation fork ->
    valued F M statics valuation use ->
    valued F M statics valuation fork ->
    exists (valuation' : env) (v : value),
      eval_simple valuation s = Some v
      /\ extended M use valuation valuation'
      /\ extended M fork valuation valuation'
      /\ admits M statics valuation' te'
      /\ valued F M statics valuation' te'
      /\ value_of valuation' n = Some v.
Proof.
  intros Hjoin Hin_terms Hstored fork te' use context uses id a created n k
    definitions s statics valuation Hfit Hcall Htest Hcreated Huse Hbrought
    Hn Hs Hvalid Hadmits Hfork Hvalued Hvalued_fork.
  destruct (reported_argument_has_a_value F M Hin_terms Hstored fork te' use
              context uses id a created n k definitions s statics valuation
              Hfit Hcall Hcreated Huse Hn Hs Hvalued)
    as (v & Heval).
  destruct (Hjoin fork te' use context uses id a created statics valuation
              Hfit Hcall Htest Hcreated Huse Hbrought Hvalid Hadmits Hfork
              Hvalued Hvalued_fork)
    as (valuation' & Hext_use & Hext & Hadm & Hvalued' & Hdefs).
  exists valuation', v.
  split; [ exact Heval | ].
  split; [ exact Hext_use | ].
  split; [ exact Hext | ].
  split; [ exact Hadm | ].
  split; [ exact Hvalued' | ].
  exact (Hdefs n k definitions s v Hn Hs Heval).
Qed.

(* A valuation that agrees with a valued one on the variables that the
   environment has is valued. *)
Lemma valued_extended (F : functions) (M : meaning F) :
  law_stored_known F M ->
  forall (te : tenv F) (statics : static_env) (valuation valuation' : env),
    extended M te valuation valuation' ->
    valued F M statics valuation te ->
    valued F M statics valuation' te.
Proof.
  intros Hknown te statics valuation valuation' Hextended
    (Hvalues & Hblocks).
  split.
  - intros x Hx. rewrite (Hextended x (Hknown te x Hx)).
    exact (Hvalues x Hx).
  - intros s w tag fields Hstored Heval.
    apply (Hblocks s w tag fields Hstored).
    destruct s as [x | sym | c]; [ | exact Heval | exact Heval ].
    cbn in Heval |- *.
    rewrite <- (Hextended x (Hknown te x (Hstored x eq_refl))).
    exact Heval.
Qed.

(* The empty valuation is valued in the first environment, where the
   static environment gives no symbol a block whose tag no relation may
   name. *)
Lemma valued_at_the_start (F : functions) (M : meaning F) :
  law_create_no_variable F M ->
  forall (te : tenv F) (statics : static_env),
    (forall sym : symbol, in_range statics (Value_symbol sym)) ->
    create F te ->
    valued F M statics [] te.
Proof.
  intros Hnone te statics Hstatics Hcreate. split.
  - intros x Hx. exfalso. exact (Hnone te x Hcreate Hx).
  - intros s w tag fields Hstored Heval Hblock.
    destruct s as [x | sym | c]; cbn in Heval.
    + discriminate Heval.
    + injection Heval as <-. exact (Hstatics sym tag fields Hblock).
    + injection Heval as <-. discriminate Hblock.
Qed.

(* After a new variable, the valuation with the value of the variable
   is valued, where that value has a tag that a relation may name. *)
Lemma valued_after_add_variable (F : functions) (M : meaning F) :
  law_add_variable_stores F M ->
  forall (te te' : tenv F) (x : variable) (k : flambda_kind)
    (statics : static_env) (valuation : env) (v : value),
    add_variable F te x k te' ->
    in_range statics v ->
    valued F M statics valuation te ->
    valued F M statics ((x, v) :: valuation) te'.
Proof.
  intros Hstores te te' x k statics valuation v Hadd Hv (Hvalues & Hblocks).
  assert (Hlookup :
    forall y : variable,
      stores M te' y ->
      (y = x /\ lookup y ((x, v) :: valuation) = Some v)
      \/ (stores M te y
          /\ lookup y ((x, v) :: valuation) = lookup y valuation)).
  { intros y Hy. destruct (Pos.eq_dec y x) as [-> | Hne].
    - left. split; [ reflexivity | ]. cbn. rewrite Pos.eqb_refl.
      reflexivity.
    - right. destruct (proj1 (Hstores te te' x y k Hadd) Hy)
        as [Heq | Hbefore]; [ contradiction | ].
      split; [ exact Hbefore | ]. cbn.
      destruct (Pos.eqb y x) eqn:Heqb; [ | reflexivity ].
      apply Pos.eqb_eq in Heqb. contradiction. }
  split.
  - intros y Hy.
    destruct (Hlookup y Hy) as [(_ & Hfound) | (Hbefore & Hsame)].
    + exists v. exact Hfound.
    + rewrite Hsame. exact (Hvalues y Hbefore).
  - intros s w tag fields Hstored Heval Hblock.
    destruct s as [y | sym | c].
    + change (lookup y ((x, v) :: valuation) = Some w) in Heval.
      destruct (Hlookup y (Hstored y eq_refl))
        as [(_ & Hfound) | (Hbefore & Hsame)].
      * rewrite Hfound in Heval. injection Heval as <-.
        exact (Hv tag fields Hblock).
      * rewrite Hsame in Heval.
        apply (Hblocks (Var y) w tag fields); [ | exact Heval | exact Hblock ].
        intros z Heq. injection Heq as <-. exact Hbefore.
    + apply (Hblocks (Symbol sym) w tag fields);
        [ intros z Heq; discriminate Heq | exact Heval | exact Hblock ].
    + apply (Hblocks (Const c) w tag fields);
        [ intros z Heq; discriminate Heq | exact Heval | exact Hblock ].
Qed.

(* A valuation that is valued in an environment is valued in one that
   stores no other variable: after a symbol is defined, and in an
   environment that a call answers unchanged. *)
Lemma valued_where_no_other_variable (F : functions) (M : meaning F)
    (te te' : tenv F) (statics : static_env) (valuation : env) :
  (forall x : variable, stores M te' x -> stores M te x) ->
  valued F M statics valuation te ->
  valued F M statics valuation te'.
Proof.
  intros Hsame (Hvalues & Hblocks). split.
  - intros x Hx. exact (Hvalues x (Hsame x Hx)).
  - intros s w tag fields Hstored.
    apply (Hblocks s w tag fields).
    intros x Hs. exact (Hsame x (Hstored x Hs)).
Qed.

Lemma valued_after_add_symbol_definition (F : functions) (M : meaning F) :
  law_add_symbol_definition_stores F M ->
  forall (te te' : tenv F) (sym : symbol) (statics : static_env)
    (valuation : env),
    add_symbol_definition F te sym te' ->
    valued F M statics valuation te ->
    valued F M statics valuation te'.
Proof.
  intros Hstores te te' sym statics valuation Hadd.
  apply valued_where_no_other_variable. intros x Hx.
  exact (proj1 (Hstores te te' sym x Hadd) Hx).
Qed.

Lemma valued_unchanged (F : functions) (M : meaning F) (te te' : tenv F)
    (statics : static_env) (valuation : env) :
  unchanged F M te te' ->
  valued F M statics valuation te ->
  valued F M statics valuation te'.
Proof.
  intros (_ & _ & _ & _ & _ & _ & Hstores & _).
  apply valued_where_no_other_variable.
  intros x Hx. exact (proj1 (Hstores x) Hx).
Qed.

(* The type that [type_simple_in_term] answered in one environment
   holds the value of the simple asked about under every valuation in
   which the simple answered has that value, and it may be given in
   every later environment: one that has the invariant and has the
   names of the first at their kinds. Simplify gives the type of an
   argument, found at a use, to a parameter in such an environment
   (simplify/join_points.ml, lines 308 to 317). *)
Lemma term_type_in_later_environment (F : functions) (M : meaning F) :
  law_alias_type_of F M ->
  law_creators_usable F M ->
  law_type_simple_in_term F M ->
  law_type_simple_in_term_alias F M ->
  forall (te later : tenv F) (s canonical : simple) (t : ty F)
    (statics : static_env) (valuation valuation' : env) (v : value),
    fits M te ->
    admits M statics valuation te ->
    type_simple_in_term F te s (t, canonical) ->
    eval_simple valuation s = Some v ->
    fits M later ->
    (forall n : name, knows M te n -> knows M later n) ->
    (forall (n : name) (k : flambda_kind),
       kind_in M te n k -> kind_in M later n k) ->
    eval_simple valuation' canonical = Some v ->
    has_type M statics valuation' v t
    /\ usable M statics valuation' later t.
Proof.
  intros Halias Husable Hterm Hterm_alias te later s canonical t statics
    valuation valuation' v Hfits Hadmits Hcall Hs Hlater Hnames Hkinds
    Hcanonical.
  destruct (Hterm_alias te s canonical t Hfits Hcall) as (k & Ht & Hat).
  destruct (Hterm te s canonical t statics valuation Hadmits Hcall)
    as (_ & Hv).
  destruct (proj1 (Halias k canonical t statics valuation v Ht) (Hv v Hs))
    as (_ & Hkind).
  split.
  - exact (proj2 (Halias k canonical t statics valuation' v Ht)
             (conj Hcanonical Hkind)).
  - destruct (Husable later statics valuation' Hlater)
      as (_ & _ & _ & Halias_usable).
    apply (Halias_usable k canonical t Ht).
    destruct canonical as [x | sym | c]; cbn in Hat |- *.
    + destruct Hat as [Hknows Hkind_in].
      split; [ exact (Hnames _ Hknows) | exact (Hkinds _ _ Hkind_in) ].
    + destruct Hat as [Hknows Hkind_in].
      split; [ exact (Hnames _ Hknows) | exact (Hkinds _ _ Hkind_in) ].
    + exact Hat.
Qed.

(* The parameters defined one after the other, where they are distinct
   and the environment has none of them: the environment answered has
   the invariant, the names of the first at their kinds, each parameter
   at its kind, no other name at a kind, and no new symbol. *)
Lemma variables_added_keeps (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  forall (params : list (variable * flambda_kind)) (te te' : tenv F),
    fits M te ->
    NoDup (map fst params) ->
    (forall param : variable * flambda_kind,
       In param params -> ~ knows M te (Name_var (fst param))) ->
    variables_added F te params te' ->
    fits M te'
    /\ (forall n : name, knows M te n -> knows M te' n)
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M te n k -> kind_in M te' n k)
    /\ (forall param : variable * flambda_kind,
          In param params ->
          knows M te' (Name_var (fst param))
          /\ kind_in M te' (Name_var (fst param)) (snd param))
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M te' n k ->
          (exists x : variable, n = Name_var x /\ In (x, k) params)
          \/ kind_in M te n k)
    /\ no_new_symbol F M te te'.
Proof.
  intros Hadd Hnames params.
  induction params as [ | [x k] params IH ];
    intros te te' Hfits Hnodup Hfresh Hadded.
  - cbn in Hadded. subst te'.
    split; [ exact Hfits | ].
    split; [ intros n Hn; exact Hn | ].
    split; [ intros n k Hk; exact Hk | ].
    split; [ intros param [] | ].
    split; [ intros n k Hk; right; exact Hk | ].
    intros sym Hsym. exact Hsym.
  - cbn in Hadded. destruct Hadded as (te1 & Hx & Hrest).
    cbn in Hnodup. inversion Hnodup as [ | x' rest Hnotin Hnodup' ]; subst.
    destruct (Hadd te te1 x k empty_static_env []
                (Value_const (Tagged_immediate 0%Z)) Hfits
                (Hfresh (x, k) (or_introl eq_refl)) Hx)
      as (Hfits1 & Hknows_x & Hkind_x & Hnames1 & Hkinds1 & _).
    destruct (Hnames te te1 x k Hx) as (Honly_names1 & Honly1).
    assert (Hfresh1 :
      forall param : variable * flambda_kind,
        In param params -> ~ knows M te1 (Name_var (fst param))).
    { intros param Hin Hknows.
      destruct (Honly_names1 _ Hknows) as [Heq | Hbefore].
      - injection Heq as Heq. apply Hnotin. rewrite <- Heq.
        exact (in_map fst params param Hin).
      - exact (Hfresh param (or_intror Hin) Hbefore). }
    destruct (IH te1 te' Hfits1 Hnodup' Hfresh1 Hrest)
      as (Hfits' & Hnames' & Hkinds' & Hparams' & Honly' & Hsymbols').
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (Hnames' n (Hnames1 n Hn)) | ].
    split; [ intros n k0 Hk; exact (Hkinds' n k0 (Hkinds1 n k0 Hk)) | ].
    split.
    { intros param [<- | Hin]; [ | exact (Hparams' param Hin) ].
      split; [ exact (Hnames' _ Hknows_x) | exact (Hkinds' _ _ Hkind_x) ]. }
    split.
    { intros n k0 Hk.
      destruct (Honly' n k0 Hk) as [(y & -> & Hin) | Hk1].
      - left. exists y. split; [ reflexivity | right; exact Hin ].
      - destruct (Honly1 n k0 Hk1) as [(-> & ->) | Hbefore].
        + left. exists x. split; [ reflexivity | left; reflexivity ].
        + right. exact Hbefore. }
    intros sym Hsym.
    destruct (Honly_names1 _ (Hsymbols' sym Hsym)) as [Heq | Hbefore];
      [ discriminate Heq | exact Hbefore ].
Qed.

(* An environment so made has the invariant, the names of the first at
   their kinds, and no symbol that the first does not have. *)
Lemma made_from_keeps (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  law_add_equation_keeps F M ->
  law_add_equation_symbols F M ->
  law_meet_keeps F M ->
  law_meet_names F M ->
  law_add_env_extension_keeps F M ->
  law_join_keeps F M ->
  law_join_names F M ->
  forall base te : tenv F,
    fits M base ->
    made_from F M base te ->
    fits M te
    /\ (forall n : name, knows M base n -> knows M te n)
    /\ (forall (n : name) (k : flambda_kind),
          kind_in M base n k -> kind_in M te n k)
    /\ no_new_symbol F M base te.
Proof.
  intros Hadd Hadd_names Hequation Hequation_symbols Hmeet Hmeet_names
    Hextension Hjoin Hjoin_names base te Hbase Hmade.
  induction Hmade
    as [ | te te' _ IH Hsame
         | te te' x k _ IH Hfresh Hx
         | te te' n t k _ IH Htype Hkind Hkind_in Hcall
         | te te' t1 t2 t k _ IH Htype1 Htype2 Hkind1 Hkind2 Hcall
         | te te' equations _ IH Hequations Hcall
         | fork te' context uses a created _ IH Hfit Hcall Hcreated ].
  - split; [ exact Hbase | ].
    split; [ intros n Hn; exact Hn | ].
    split; [ intros n k Hk; exact Hk | intros sym Hsym; exact Hsym ].
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct Hsame as (Hfits' & Hsame_names & Hsame_kinds & _).
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (proj2 (Hsame_names n) (Hnames n Hn)) | ].
    split;
      [ intros n k Hk; exact (proj2 (Hsame_kinds n k) (Hkinds n k Hk)) | ].
    intros sym Hsym. exact (Hsymbols sym (proj1 (Hsame_names _) Hsym)).
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct (Hadd te te' x k empty_static_env []
                (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
      as (Hfits' & _ & _ & Hnames' & Hkinds' & _).
    destruct (Hadd_names te te' x k Hx) as (Honly & _).
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (Hnames' n (Hnames n Hn)) | ].
    split; [ intros n k0 Hk; exact (Hkinds' n k0 (Hkinds n k0 Hk)) | ].
    intros sym Hsym.
    destruct (Honly _ Hsym) as [Heq | Hbefore];
      [ discriminate Heq | exact (Hsymbols sym Hbefore) ].
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct (Hequation te te' n t k Hfits Htype Hkind Hkind_in Hcall)
      as (Hfits' & Hnames' & Hkinds').
    split; [ exact Hfits' | ].
    split; [ intros n0 Hn; exact (Hnames' n0 (Hnames n0 Hn)) | ].
    split; [ intros n0 k0 Hk; exact (Hkinds' n0 k0 (Hkinds n0 k0 Hk)) | ].
    intros sym Hsym.
    exact (Hsymbols sym
             (Hequation_symbols te te' n t k Hfits Htype Hkind Hkind_in
                Hcall sym Hsym)).
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct (Hmeet te te' t1 t2 t k Hfits Htype1 Htype2 Hkind1 Hkind2
                Hcall)
      as (Hfits' & _ & _ & Hnames').
    destruct (Hmeet_names te te' t1 t2 t Hfits Htype1 Htype2 Hcall)
      as (Hkinds' & Hsymbols').
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (Hnames' n (Hnames n Hn)) | ].
    split; [ intros n k0 Hk; exact (Hkinds' n k0 (Hkinds n k0 Hk)) | ].
    intros sym Hsym. exact (Hsymbols sym (Hsymbols' sym Hsym)).
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct (Hextension te te' equations Hfits Hequations Hcall)
      as (Hfits' & Hnames' & Hkinds' & _ & Hsymbols').
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (Hnames' n (Hnames n Hn)) | ].
    split; [ intros n k0 Hk; exact (Hkinds' n k0 (Hkinds n k0 Hk)) | ].
    intros sym Hsym. exact (Hsymbols sym (Hsymbols' sym Hsym)).
  - destruct IH as (Hfits & Hnames & Hkinds & Hsymbols).
    destruct (Hjoin fork te' context uses a created Hfit Hcall Hcreated)
      as (Hfits' & Hnames' & Hkinds' & _).
    destruct (Hjoin_names fork te' context uses a Hfit Hcall)
      as (Hsymbols' & _).
    split; [ exact Hfits' | ].
    split; [ intros n Hn; exact (Hnames' n (Hnames n Hn)) | ].
    split; [ intros n k0 Hk; exact (Hkinds' n k0 (Hkinds n k0 Hk)) | ].
    intros sym Hsym. exact (Hsymbols sym (Hsymbols' sym Hsym)).
Qed.

(* The inputs of the join that Simplify calls fit
   (simplify/join_points.ml, lines 308 to 317 and 411 to 414): the fork
   is an environment with the parameters defined, and a use has the
   invariant, the names of that environment at their kinds, each
   parameter at its kind, and no symbol that the environment does not
   have. [made_from_keeps] gives the second and the fourth of a use that
   is made from the environment. *)
Lemma joinable_where_made (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  law_joinable F M ->
  forall (base fork use : tenv F) (context : join_context F)
    (params : list (variable * flambda_kind)),
    fits M base ->
    NoDup (map fst params) ->
    (forall param : variable * flambda_kind,
       In param params -> ~ knows M base (Name_var (fst param))) ->
    variables_added F base params fork ->
    fits M use ->
    (forall (n : name) (k : flambda_kind),
       kind_in M base n k -> kind_in M use n k) ->
    no_new_symbol F M base use ->
    (forall param : variable * flambda_kind,
       In param params -> kind_in M use (Name_var (fst param)) (snd param)) ->
    fits M fork /\ joinable M fork context use.
Proof.
  intros Hadd Hnames Hjoinable base fork use context params Hfits Hnodup
    Hfresh Hfork Huse Hkinds Hsymbols Hparams.
  destruct (variables_added_keeps F M Hadd Hnames params base fork Hfits
              Hnodup Hfresh Hfork)
    as (Hfits_fork & Hnames_fork & _ & _ & Honly & _).
  split; [ exact Hfits_fork | ].
  apply (Hjoinable fork use context Hfits_fork Huse).
  - intros sym Hsym. exact (Hnames_fork _ (Hsymbols sym Hsym)).
  - intros n k _ Hk. destruct (Honly n k Hk) as [(x & -> & Hin) | Hbase].
    + exact (Hparams (x, k) Hin).
    + exact (Hkinds n k Hbase).
Qed.

(* An environment that is made from another by calls that keep what is
   held equal: a call that answers the environment unchanged, and a
   call of [call_step] on an environment that has the invariant. *)
Inductive made_by_calls (F : functions) (M : meaning F) (base : tenv F)
    : tenv F -> Prop :=
  | Calls_none : made_by_calls F M base base
  | Calls_unchanged (te te' : tenv F) :
    made_by_calls F M base te ->
    unchanged F M te te' ->
    made_by_calls F M base te'
  | Calls_step (te te' : tenv F) :
    made_by_calls F M base te ->
    fits M te ->
    call_step F M te te' ->
    made_by_calls F M base te'.

(* An environment so made holds equal what the first holds equal. *)
Lemma made_by_calls_keeps_equal (F : functions) (M : meaning F) :
  law_call_keeps_equal F M ->
  forall base te : tenv F,
    made_by_calls F M base te -> keeps_equal F M base te.
Proof.
  intros Hkept base te Hmade.
  induction Hmade as [ | te te' _ IH Hsame | te te' _ IH Hfits Hstep ];
    intros s1 s2 Hequal.
  - exact Hequal.
  - destruct Hsame as (_ & _ & _ & _ & _ & _ & _ & Hsame & _).
    exact (proj2 (Hsame s1 s2) (IH s1 s2 Hequal)).
  - exact (Hkept te te' Hfits Hstep s1 s2 (IH s1 s2 Hequal)).
Qed.

(* The law of an alias, for a client: after an equation that gives a
   name the alias type of a simple, every valuation that a later
   environment admits gives the name the value of the simple, or gives
   neither a value. *)
Lemma alias_holds_later (F : functions) (M : meaning F) :
  law_alias_made F M ->
  law_call_keeps_equal F M ->
  law_equal_forces F M ->
  forall (te te' later : tenv F) (n : name) (a : simple) (k : flambda_kind)
    (t : ty F) (statics : static_env) (valuation : env),
    fits M te ->
    local_class F M te (simple_of_name n) \/ local_class F M te a
    \/ holds_all_equal F M te ->
    alias_type_of F k a t ->
    add_equation F te n t te' ->
    made_by_calls F M te' later ->
    admits M statics valuation later ->
    value_of valuation n = eval_simple valuation a.
Proof.
  intros Hmade Hkept Hforces te te' later n a k t statics valuation Hfits
    Hlocal Ht Hadd Hlater Hadmits.
  exact (Hforces later (simple_of_name n) a statics valuation
           (made_by_calls_keeps_equal F M Hkept te' later Hlater
              (simple_of_name n) a
              (Hmade te te' n a k t Hfits Hlocal Ht Hadd))
           Hadmits).
Qed.

(* What Simplify records for an argument at a use of a continuation
   (simplify/env/continuation_uses_env.ml, lines 75 to 88): the type
   that the meet of the argument's type with the binder's type answers,
   or the argument's type where the meet answers bottom. It is the
   argument's type, where that is an alias type. *)
Lemma recorded_type_is_the_alias (F : functions) (M : meaning F) :
  law_meet_of_alias F M ->
  forall (te : tenv F) (k : flambda_kind) (a : simple)
    (argument binder : ty F) (answer : or_bottom (ty F * tenv F)),
    fits M te ->
    type_fits M te argument ->
    alias_type_of F k a argument ->
    meet F te argument binder answer ->
    match answer with
    | Ok (t, _) => t
    | Bottom => argument
    end
    = argument.
Proof.
  intros Hmeet te k a argument binder [ | [t te']] Hfits Htype Halias Hcall;
    [ reflexivity | ].
  exact (Hmeet te te' k a argument binder t Hfits Htype Halias Hcall).
Qed.

(* What Simplify does for a parameter whose binder states a subkind
   (simplify/join_points.ml, lines 286 to 301): the type that the
   binder gives is met with the recorded type of the argument, and the
   type answered is given to the parameter. Where the recorded type is
   the alias type of the argument, every valuation that a later
   environment admits gives the parameter the value of the argument, or
   gives neither a value. *)
Lemma parameter_met_holds_its_argument (F : functions) (M : meaning F) :
  law_meet_with_alias F M ->
  law_meet_keeps F M ->
  law_alias_made F M ->
  law_call_keeps_equal F M ->
  law_equal_forces F M ->
  forall (te te1 te' later : tenv F) (w : width) (p : variable) (a : simple)
    (k : flambda_kind) (ps : param_subkind) (binder recorded t : ty F)
    (statics : static_env) (valuation : env),
    fits M te ->
    type_fits M te binder ->
    type_fits M te recorded ->
    kind F binder k ->
    kind F recorded k ->
    unknown_with_subkind F w k ps binder ->
    alias_type_of F k a recorded ->
    meet F te binder recorded (Ok (t, te1)) ->
    local_class F M te1 (Var p) \/ local_class F M te1 a
    \/ holds_all_equal F M te1 ->
    add_equation F te1 (Name_var p) t te' ->
    made_by_calls F M te' later ->
    admits M statics valuation later ->
    lookup p valuation = eval_simple valuation a.
Proof.
  intros Hwith Hkeeps Hmade Hkept Hforces te te1 te' later w p a k ps binder
    recorded t statics valuation Hfits Hbinder Hrecorded Hkind_binder
    Hkind_recorded Hbinder_type Halias Hmeet Hlocal Hadd Hlater Hadmits.
  rewrite (Hwith te te1 w k k ps a binder recorded t Hfits Hrecorded
             Hbinder_type Halias Hmeet) in Hadd.
  pose proof (proj1 (Hkeeps te te1 binder recorded t k Hfits Hbinder
                       Hrecorded Hkind_binder Hkind_recorded Hmeet))
    as Hfits1.
  exact (alias_holds_later F M Hmade Hkept Hforces te1 te' later (Name_var p)
           a k recorded statics valuation Hfits1 Hlocal Halias Hadd Hlater
           Hadmits).
Qed.

(* What Simplify does for the variable of a [Let]: the variable is
   defined, and then given a type. The environment answered has the
   invariant, and has the names that the first had and the new
   variable, and no other; it stores no other variable, but one that
   the library has from the start. *)
Lemma variable_defined_with_a_type (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_equation_keeps F M ->
  law_new_variable_equation F M ->
  forall (te te1 te2 : tenv F) (x : variable) (k : flambda_kind) (t : ty F),
    fits M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te1 ->
    type_fits M te1 t ->
    kind F t k ->
    add_equation F te1 (Name_var x) t te2 ->
    fits M te2
    /\ (forall n : name, knows M te2 n <-> n = Name_var x \/ knows M te n)
    /\ forall y : variable,
         stores M te2 y ->
         y = x \/ stores M te y \/ imported M (Name_var y).
Proof.
  intros Hadd Hequation Hnew te te1 te2 x k t Hfits Hfresh Hx Htype Hkind
    Hcall.
  destruct (Hadd te te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & Hx_known & Hx_kind & Hnames1 & _).
  destruct (Hequation te1 te2 (Name_var x) t k Hfits1 Htype Hkind Hx_kind
              Hcall)
    as (Hfits2 & Hnames2 & _).
  destruct (Hnew te te1 te2 x k t Hfits Hfresh Hx Htype Hkind Hcall)
    as (Hknown & Hstored).
  split; [ exact Hfits2 | ]. split; [ | exact Hstored ].
  intros n. split; [ exact (Hknown n) | ].
  intros [-> | Hbefore].
  - exact (Hnames2 _ Hx_known).
  - exact (Hnames2 _ (Hnames1 _ Hbefore)).
Qed.

(* The same step keeps an environment plain, where the type given is
   plain. *)
Lemma variable_defined_keeps_plain (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_plain_mild F M ->
  law_plain_env_kept F M ->
  law_add_equation_plain F M ->
  forall (te te1 te2 : tenv F) (x : variable) (k : flambda_kind) (t : ty F),
    fits M te ->
    plain_env M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te1 ->
    type_fits M te1 t ->
    plain M t ->
    kind F t k ->
    add_equation F te1 (Name_var x) t te2 ->
    plain_env M te2.
Proof.
  intros Hadd Hmild Hplain_kept Hplain te te1 te2 x k t Hfits Hplain_te
    Hfresh Hx Htype Hplain_t Hkind Hcall.
  destruct (Hadd te te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & _ & Hx_kind & _).
  exact (proj2 (Hplain te1 te2 (Name_var x) t k Hfits1
                  (proj1 Hplain_kept te te1 x k Hx Hplain_te) Htype
                  (Hmild t Hplain_t) Hkind Hx_kind Hcall)
           Hplain_t).
Qed.

(* What Simplify does for the variable of a [Let], with the values:
   the variable is defined, and it is given a type that holds its
   value. The valuation with that value extends to one that the
   environment answered admits, and that is valued there if the
   valuation with the value was valued after the definition
   ([valued_after_add_variable]). The equation is in its domain,
   whatever the type and the environment are. *)
Lemma let_step_admitted (F : functions) (M : meaning F) :
  law_kind F M ->
  law_add_variable F M ->
  law_add_equation F M ->
  forall (te te1 te2 : tenv F) (x : variable) (k : flambda_kind) (t : ty F)
    (statics : static_env) (valuation : env) (v : value),
    fits M te ->
    ~ knows M te (Name_var x) ->
    add_variable F te x k te1 ->
    kind F t k ->
    usable M statics ((x, v) :: valuation) te1 t ->
    statics_valid statics ->
    admits M statics valuation te ->
    has_type M statics ((x, v) :: valuation) v t ->
    add_equation F te1 (Name_var x) t te2 ->
    exists valuation' : env,
      extended M te1 ((x, v) :: valuation) valuation'
      /\ admits M statics valuation' te2
      /\ (valued F M statics ((x, v) :: valuation) te1 ->
          valued F M statics valuation' te2).
Proof.
  intros Hkind Hadd Hequation te te1 te2 x k t statics valuation v Hfits
    Hfresh Hx Ht Husable Hvalid Hadmits Hv Hcall.
  destruct (Hadd te te1 x k statics valuation v Hfits Hfresh Hx)
    as (Hfits1 & _ & _ & _ & _ & Hadmits1).
  assert (Hvalue : value_of ((x, v) :: valuation) (Name_var x) = Some v).
  { unfold value_of. cbn. rewrite Pos.eqb_refl. reflexivity. }
  exact (Hequation te1 te2 (Name_var x) t statics ((x, v) :: valuation) v
           Hfits1
           (or_introl
              (ex_intro _ x
                 (ex_intro _ k
                    (conj eq_refl
                       (conj (Untyped_defined F M te te1 x k Hfits Hfresh Hx)
                          Ht)))))
           Husable Hvalid
           (Hadmits1 Hadmits
              (Hkind t k statics ((x, v) :: valuation) v Ht Hv))
           Hvalue Hv Hcall).
Qed.

(* The parameters of a handler, defined one after the other where they
   are distinct and the environment has none of them: the environment
   answered has given no type to any of them. *)
Lemma untyped_after_variables_added (F : functions) (M : meaning F) :
  forall (params : list (variable * flambda_kind)) (te te' : tenv F)
    (x : variable) (k : flambda_kind),
    untyped F M te x k ->
    ~ In x (map fst params) ->
    variables_added F te params te' ->
    untyped F M te' x k.
Proof.
  induction params as [ | [y k'] params IH ];
    intros te te' x k Hx Hnotin Hadded.
  - cbn in Hadded. subst te'. exact Hx.
  - cbn in Hadded. destruct Hadded as (te1 & Hy & Hrest).
    apply (IH te1 te' x k); [ | | exact Hrest ].
    + apply (Untyped_variable F M te te1 x y k k' Hx); [ | exact Hy ].
      intros Heq. apply Hnotin. left. exact Heq.
    + intros Hin. apply Hnotin. right. exact Hin.
Qed.

Lemma parameters_untyped (F : functions) (M : meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  forall (params : list (variable * flambda_kind)) (base te : tenv F),
    fits M base ->
    NoDup (map fst params) ->
    (forall param : variable * flambda_kind,
       In param params -> ~ knows M base (Name_var (fst param))) ->
    variables_added F base params te ->
    forall param : variable * flambda_kind,
      In param params -> untyped F M te (fst param) (snd param).
Proof.
  intros Hadd Hnames params.
  induction params as [ | [x k] params IH ];
    intros base te Hfits Hnodup Hfresh Hadded param Hin.
  - destruct Hin.
  - cbn in Hadded. destruct Hadded as (te1 & Hx & Hrest).
    cbn in Hnodup. inversion Hnodup as [ | x' rest Hnotin Hnodup' ]; subst.
    destruct Hin as [<- | Hin].
    + exact (untyped_after_variables_added F M params te1 te x k
               (Untyped_defined F M base te1 x k Hfits
                  (Hfresh (x, k) (or_introl eq_refl)) Hx)
               Hnotin Hrest).
    + destruct (Hadd base te1 x k empty_static_env []
                  (Value_const (Tagged_immediate 0%Z)) Hfits
                  (Hfresh (x, k) (or_introl eq_refl)) Hx)
        as (Hfits1 & _).
      destruct (Hnames base te1 x k Hx) as (Honly1 & _).
      apply (IH te1 te Hfits1 Hnodup'); [ | exact Hrest | exact Hin ].
      intros param' Hin' Hknows.
      destruct (Honly1 _ Hknows) as [Heq | Hbefore].
      * injection Heq as Heq. apply Hnotin. rewrite <- Heq.
        exact (in_map fst params param' Hin').
      * exact (Hfresh param' (or_intror Hin') Hbefore).
Qed.

(* The type that [type_simple_in_term] answers is plain: it is an alias
   type. Simplify meets it with the type of a binder at a use of a
   continuation, and with the type of one naked immediate in an arm of
   a [Switch] (simplify/simplify_switch_expr.ml, lines 1063 to 1067). *)
Lemma term_type_is_plain (F : functions) (M : meaning F) :
  law_type_simple_in_term_alias F M ->
  law_plain_creators F M ->
  forall (te : tenv F) (s canonical : simple) (t : ty F),
    fits M te -> type_simple_in_term F te s (t, canonical) -> plain M t.
Proof.
  intros Halias Hplain te s canonical t Hfits Hcall.
  destruct (Halias te s canonical t Hfits Hcall) as (k & Ht & _).
  exact (proj1 Hplain k canonical t Ht).
Qed.

(* A meet of two plain types in a plain environment is in the domain of
   the meet, and so is a meet with a type that a binder gives where it
   states nothing. *)
Lemma plain_meet_in_domain (F : functions) (M : meaning F) :
  law_plain_mild F M ->
  forall (te : tenv F) (t1 t2 : ty F),
    plain_env M te -> plain M t1 -> plain M t2 -> meet_in_domain F M te t1 t2.
Proof.
  intros Hmild te t1 t2 Hte H1 H2. left.
  split; [ exact Hte | ]. left. exact (conj H1 (Hmild t2 H2)).
Qed.

Lemma binder_meet_in_domain (F : functions) (M : meaning F) (te : tenv F)
    (w : width) (k : flambda_kind) (ps : param_subkind)
    (binder other : ty F) :
  states_nothing k ps ->
  unknown_with_subkind F w k ps binder ->
  meet_in_domain F M te binder other /\ meet_in_domain F M te other binder.
Proof.
  intros Hnothing Hbinder.
  assert (Hof : binder_type_of_nothing F binder)
    by (exists w, k, ps; exact (conj Hnothing Hbinder)).
  split; [ right; left; exact Hof | right; right; exact Hof ].
Qed.

(* A type that a binder gives where it states nothing is plain. *)
Lemma binder_of_nothing_is_plain (F : functions) (M : meaning F) :
  law_plain_creators F M ->
  forall t : ty F, binder_type_of_nothing F t -> plain M t.
Proof.
  intros Hplain t (w & k & ps & Hnothing & Ht).
  destruct Hplain as (_ & _ & _ & _ & _ & _ & _ & Hbinder & _).
  apply (Hbinder w k ps t); [ | exact Ht ].
  destruct Hnothing as [(-> & nullable & ->) | (number & ->)].
  - destruct nullable; [ right; left | right; right; left ]; reflexivity.
  - left. discriminate.
Qed.

(* An answer of [meet_shape] that is an environment is the answer of
   one call of [call_step]: of the meet. So it keeps what the
   environment holds equal and what it passes over
   ([law_call_keeps_equal], [law_call_keeps_passed_over]). *)
Lemma meet_shape_is_a_call (F : functions) (M : meaning F) :
  law_meet_shape F ->
  forall (te te' : tenv F) (t shape : ty F),
    meet_shape F te t shape (Ok te') -> call_step F M te te'.
Proof.
  intros Hshape te te' t shape Hanswer.
  destruct (proj1 (Hshape te t shape) te' Hanswer) as (t' & Hmeet).
  exact (Step_meet F M te te' t shape t' Hmeet).
Qed.

(* THE STEP OF THE [Let] OF [%untag_imm], as Simplify does it
   (simplify/simplify_unary_primitive.ml, lines 170 to 186, and
   simplify/simplify_common.ml, lines 56 to 72): the type of the
   argument in a term is asked, the variable is defined at the kind of
   the naked immediates, and [meet_shape] is called on that type and
   the shape of the variable. Where the argument is the tagged
   immediate of a number in a valuation that the plain environment
   admits, the answer is an environment, and not bottom. That
   environment admits the valuation with the naked immediate of the
   number for the variable, extended on new variables only; it has the
   invariant; IT IS PLAIN; and it has no new variable. The lemma does
   not say in which way the environment holds "the argument is the
   tagged immediate of the variable": a client does not need to know
   it. Where the answer is bottom, Simplify gives the variable the
   bottom type and answers that the term is invalid (lines 62 to 68);
   by this lemma the argument is then a tagged immediate in no
   valuation that the environment admits. *)
Lemma untag_let_step (F : functions) (M : meaning F) :
  law_kind_returns F ->
  law_alias_type_of F M ->
  law_creators_usable F M ->
  law_add_variable F M ->
  law_type_simple_in_term F M ->
  law_type_simple_in_term_alias F M ->
  law_meet F M ->
  law_meet_keeps F M ->
  law_plain_mild F M ->
  law_plain_creators F M ->
  law_plain_env_kept F M ->
  law_meet_plain F M ->
  law_meet_shape F ->
  law_tagged_immediate_alias_to F M ->
  law_tagged_immediate_alias_to_kind F ->
  law_tagged_immediate_alias_to_usable F M ->
  law_tagged_immediate_alias_to_plain F M ->
  forall (te te1 : tenv F) (o c : simple) (t_o shape : ty F) (u : variable)
    (answer : or_bottom (tenv F)) (statics : static_env) (valuation : env)
    (i : Z),
    fits M te ->
    plain_env M te ->
    statics_valid statics ->
    admits M statics valuation te ->
    ~ knows M te (Name_var u) ->
    type_simple_in_term F te o (t_o, c) ->
    kind F t_o Value ->
    eval_simple valuation o = Some (Value_const (Tagged_immediate i)) ->
    add_variable F te u (Naked_number Kind_naked_immediate) te1 ->
    tagged_immediate_alias_to F u shape ->
    meet_shape F te1 t_o shape answer ->
    exists (te' : tenv F) (valuation' : env),
      answer = Ok te'
      /\ extended M te1 ((u, Value_const (Naked_immediate i)) :: valuation)
           valuation'
      /\ admits M statics valuation' te'
      /\ (valued F M statics
            ((u, Value_const (Naked_immediate i)) :: valuation) te1 ->
          valued F M statics valuation' te')
      /\ fits M te'
      /\ plain_env M te'
      /\ no_new_variable F M te1 te'.
Proof.
  intros Hkind_returns Halias Husable Hadd Hterm Hterm_alias Hmeet Hkeeps
    Hmild Hcreators Hplain_kept Hmeet_plain Hshape Hvalues Hshape_kind
    Hshape_usable Hshape_plain te te1 o c t_o shape u answer statics
    valuation i Hfits Hplain Hvalid Hadmits Hfresh Hcall Hkind_o Ho Hu Hs
    Hanswer.
  set (valuation1 := (u, Value_const (Naked_immediate i)) :: valuation).
  destruct (Hadd te te1 u (Naked_number Kind_naked_immediate) statics
              valuation (Value_const (Naked_immediate i)) Hfits Hfresh Hu)
    as (Hfits1 & Hknows_u & Hkind_u & Hnames & Hkinds & Hadmits1).
  assert (Hadmits_1 : admits M statics valuation1 te1)
    by exact (Hadmits1 Hadmits eq_refl).
  destruct (Hterm te o c t_o statics valuation Hadmits Hcall) as (Hc & _).
  destruct (Hterm_alias te o c t_o Hfits Hcall) as (k & Ht_o & Hat).
  assert (Hc1 : eval_simple valuation1 c
                = Some (Value_const (Tagged_immediate i))).
  { rewrite <- Ho, <- Hc.
    destruct c as [x | sym | const]; cbn; try reflexivity.
    destruct Hat as [Hknows_x _].
    destruct (Pos.eqb x u) eqn:Hx; [ | reflexivity ].
    apply Pos.eqb_eq in Hx. subst x. contradiction. }
  destruct (term_type_in_later_environment F M Halias Husable Hterm
              Hterm_alias te te1 o c t_o statics valuation valuation1
              (Value_const (Tagged_immediate i)) Hfits Hadmits Hcall Ho
              Hfits1 Hnames Hkinds Hc1)
    as (Hv_o & Husable_o).
  assert (Husable_s : usable M statics valuation1 te1 shape)
    by exact (Hshape_usable te1 u shape statics valuation1 Hfits1
                (conj Hknows_u Hkind_u) Hs).
  assert (Hv_s : has_type M statics valuation1
                   (Value_const (Tagged_immediate i)) shape).
  { apply (Hvalues u shape statics valuation1 _ Hs).
    exists i. split; [ reflexivity | ].
    unfold valuation1. cbn. rewrite Pos.eqb_refl. reflexivity. }
  assert (Hplain1 : plain_env M te1)
    by exact (proj1 Hplain_kept te te1 u _ Hu Hplain).
  assert (Hplain_o : plain M t_o)
    by exact (term_type_is_plain F M Hterm_alias Hcreators te o c t_o Hfits
                Hcall).
  assert (Hplain_s : plain M shape) by exact (Hshape_plain u shape Hs).
  assert (Hdomain : meet_in_domain F M te1 t_o shape)
    by exact (plain_meet_in_domain F M Hmild te1 t_o shape Hplain1 Hplain_o
                Hplain_s).
  destruct (Hkind_returns shape) as (k_s & Hk_s).
  pose proof (Hshape_kind u shape k_s Hs Hk_s) as Hvalue. subst k_s.
  destruct (Hshape te1 t_o shape) as (Hok & Hbottom).
  destruct answer as [ | te'].
  - destruct (Hmeet te1 t_o shape Bottom statics valuation1 _ Hfits1 Hdomain
                Husable_o Husable_s Hvalid Hadmits_1 Hv_o Hv_s
                (Hbottom Hanswer))
      as (t & te' & valuation' & Hfalse & _).
    discriminate Hfalse.
  - destruct (Hok te' Hanswer) as (t' & Hmeet_call).
    destruct (Hmeet te1 t_o shape (Ok (t', te')) statics valuation1 _ Hfits1
                Hdomain Husable_o Husable_s Hvalid Hadmits_1 Hv_o Hv_s
                Hmeet_call)
      as (t & te'' & valuation' & Hsame & Hextended & Hadmits' & _ & _
          & Hvalued).
    injection Hsame as Ht Hte. subst t te''.
    destruct (Hkeeps te1 te' t_o shape t' Value Hfits1 (proj1 Husable_o)
                (proj1 Husable_s) Hkind_o Hk_s Hmeet_call)
      as (Hfits' & _).
    destruct (Hmeet_plain te1 te' t_o shape t' Value Hfits1 Hplain1
                (proj1 Husable_o) (proj1 Husable_s)
                (or_introl (conj Hplain_o (Hmild shape Hplain_s))) Hkind_o
                Hk_s Hmeet_call)
      as (Hnew & Hboth).
    exists te', valuation'.
    split; [ reflexivity | ].
    split; [ exact Hextended | ].
    split; [ exact Hadmits' | ].
    split; [ exact Hvalued | ].
    split; [ exact Hfits' | ].
    split; [ exact (proj1 (Hboth Hplain_o Hplain_s)) | exact Hnew ].
Qed.

(* THE MEET AT AN ARM OF A [Switch], in a plain environment
   (simplify/simplify_switch_expr.ml, lines 1050 to 1061): the type of
   the scrutinee in a term is met with the type of the one naked
   immediate of the arm. Where the scrutinee is that naked immediate
   in a valuation that the environment admits, the meet answers a type
   and an environment, and not bottom. That environment admits the
   valuation, extended on new variables only; it has the invariant; it
   is plain; and it has no new variable. The environment that
   [untag_let_step] answers is plain, so this lemma is of the [Switch]
   on the variable of that [Let] too. *)
Lemma switch_arm_in_plain_environment (F : functions) (M : meaning F) :
  law_kind_returns F ->
  law_alias_type_of F M ->
  law_creators_usable F M ->
  law_more_creators_usable F M ->
  law_type_simple_in_term F M ->
  law_type_simple_in_term_alias F M ->
  law_these_naked_immediates F M ->
  law_this_naked_immediate F ->
  law_meet F M ->
  law_meet_keeps F M ->
  law_meet_ok_one_kind F ->
  law_plain_mild F M ->
  law_plain_creators F M ->
  law_meet_plain F M ->
  forall (te : tenv F) (s c : simple) (t_s t_d : ty F) (d : Z)
    (answer : or_bottom (ty F * tenv F)) (statics : static_env)
    (valuation : env),
    fits M te ->
    plain_env M te ->
    statics_valid statics ->
    admits M statics valuation te ->
    type_simple_in_term F te s (t_s, c) ->
    this_naked_immediate F d t_d ->
    meet F te t_s t_d answer ->
    eval_simple valuation s = Some (Value_const (Naked_immediate d)) ->
    exists (t : ty F) (te' : tenv F) (valuation' : env),
      answer = Ok (t, te')
      /\ extended M te valuation valuation'
      /\ admits M statics valuation' te'
      /\ (valued F M statics valuation te ->
          valued F M statics valuation' te')
      /\ fits M te'
      /\ plain_env M te'
      /\ no_new_variable F M te te'.
Proof.
  intros Hkind_returns Halias Husable Hmore Hterm Hterm_alias Hnaked Hthis
    Hmeet Hkeeps Hone Hmild Hcreators Hmeet_plain te s c t_s t_d d answer
    statics valuation Hfits Hplain Hvalid Hadmits Hcall Hd Hanswer Hs.
  destruct (Hterm te s c t_s statics valuation Hadmits Hcall) as (Hc & _).
  rewrite Hs in Hc.
  destruct (term_type_in_later_environment F M Halias Husable Hterm
              Hterm_alias te te s c t_s statics valuation valuation _ Hfits
              Hadmits Hcall Hs Hfits (fun n H => H) (fun n k H => H) Hc)
    as (Hv_s & Husable_s).
  pose proof (Hthis d t_d Hd) as Hset.
  destruct (Hmore te statics valuation Hfits) as (_ & _ & _ & Hnaked_usable).
  pose proof (Hnaked_usable [d] t_d Hset) as Husable_d.
  assert (Hv_d : has_type M statics valuation
                   (Value_const (Naked_immediate d)) t_d).
  { apply (Hnaked [d] t_d statics valuation _ Hset).
    exists d. split; [ reflexivity | left; reflexivity ]. }
  assert (Hplain_s : plain M t_s)
    by exact (term_type_is_plain F M Hterm_alias Hcreators te s c t_s Hfits
                Hcall).
  assert (Hplain_d : plain M t_d).
  { destruct Hcreators as (_ & _ & Hthis_plain & _).
    exact (Hthis_plain d t_d Hd). }
  destruct (Hmeet te t_s t_d answer statics valuation _ Hfits
              (plain_meet_in_domain F M Hmild te t_s t_d Hplain Hplain_s
                 Hplain_d)
              Husable_s Husable_d Hvalid Hadmits Hv_s Hv_d Hanswer)
    as (t & te' & valuation' & Hsame & Hextended & Hadmits' & _ & _
        & Hvalued).
  subst answer.
  destruct (Hkind_returns t_s) as (k & Hk_s).
  destruct (Hkind_returns t_d) as (k_d & Hk_d).
  pose proof (Hone te te' t_s t_d t k k_d Hk_s Hk_d Hanswer) as Hkinds.
  subst k_d.
  destruct (Hkeeps te te' t_s t_d t k Hfits (proj1 Husable_s)
              (proj1 Husable_d) Hk_s Hk_d Hanswer)
    as (Hfits' & _).
  destruct (Hmeet_plain te te' t_s t_d t k Hfits Hplain (proj1 Husable_s)
              (proj1 Husable_d)
              (or_introl (conj Hplain_s (Hmild t_d Hplain_d))) Hk_s Hk_d
              Hanswer)
    as (Hnew & Hboth).
  exists t, te', valuation'.
  split; [ reflexivity | ].
  split; [ exact Hextended | ].
  split; [ exact Hadmits' | ].
  split; [ exact Hvalued | ].
  split; [ exact Hfits' | ].
  split; [ exact (proj1 (Hboth Hplain_s Hplain_d)) | exact Hnew ].
Qed.

(* THE STEP OF THE [Let] OF [%tag_imm], as Simplify does it
   (simplify/simplify_unary_primitive.ml, lines 208 to 216, and
   simplify/env/downwards_env.ml, lines 422 to 426): the type of the
   argument in a term is asked, [tag_immediate] makes a type of it,
   and the variable is defined at the kind of that type and given it.
   Where the argument is the naked immediate of a number in a
   valuation that the environment admits, the environment answered
   admits the valuation with the tagged immediate of the number for
   the variable, extended on new variables only; it has the invariant;
   and it is plain if the first environment is. The equation is in
   its domain whatever the environment is: the variable is new. *)
Lemma tag_let_step (F : functions) (M : meaning F) :
  law_kind F M ->
  law_alias_type_of F M ->
  law_creators_usable F M ->
  law_add_variable F M ->
  law_type_simple_in_term F M ->
  law_type_simple_in_term_alias F M ->
  law_add_equation F M ->
  law_add_equation_keeps F M ->
  law_plain_mild F M ->
  law_plain_env_kept F M ->
  law_add_equation_plain F M ->
  law_tag_immediate F M ->
  law_tag_immediate_usable F M ->
  law_tag_immediate_plain F M ->
  forall (te te1 te2 : tenv F) (n c : simple) (t_n tagged : ty F)
    (x : variable) (k : flambda_kind) (statics : static_env)
    (valuation : env) (i : Z),
    fits M te ->
    statics_valid statics ->
    admits M statics valuation te ->
    ~ knows M te (Name_var x) ->
    type_simple_in_term F te n (t_n, c) ->
    kind F t_n (Naked_number Kind_naked_immediate) ->
    eval_simple valuation n = Some (Value_const (Naked_immediate i)) ->
    tag_immediate F t_n tagged ->
    kind F tagged k ->
    add_variable F te x k te1 ->
    add_equation F te1 (Name_var x) tagged te2 ->
    exists valuation' : env,
      extended M te1 ((x, Value_const (Tagged_immediate i)) :: valuation)
        valuation'
      /\ admits M statics valuation' te2
      /\ (valued F M statics
            ((x, Value_const (Tagged_immediate i)) :: valuation) te1 ->
          valued F M statics valuation' te2)
      /\ fits M te2
      /\ (plain_env M te -> plain_env M te2).
Proof.
  intros Hkind Halias Husable Hadd Hterm Hterm_alias Hequation Hkeeps
    Hmild Hplain_kept Hplain Htag Htag_usable Htag_plain te te1 te2 n c t_n
    tagged x k statics valuation i Hfits Hvalid Hadmits Hfresh Hcall Hkind_n
    Hn Htagged Hk Hx Heq.
  set (valuation1 := (x, Value_const (Tagged_immediate i)) :: valuation).
  destruct (Hadd te te1 x k statics valuation
              (Value_const (Tagged_immediate i)) Hfits Hfresh Hx)
    as (Hfits1 & Hknows_x & Hkind_x & Hnames & Hkinds & _).
  destruct (Hterm te n c t_n statics valuation Hadmits Hcall) as (Hc & _).
  destruct (Hterm_alias te n c t_n Hfits Hcall) as (k_n & Ht_n & Hat).
  assert (Hc1 : eval_simple valuation1 c
                = Some (Value_const (Naked_immediate i))).
  { rewrite <- Hn, <- Hc.
    destruct c as [y | sym | const]; cbn; try reflexivity.
    destruct Hat as [Hknows_y _].
    destruct (Pos.eqb y x) eqn:Hy; [ | reflexivity ].
    apply Pos.eqb_eq in Hy. subst y. contradiction. }
  destruct (term_type_in_later_environment F M Halias Husable Hterm
              Hterm_alias te te1 n c t_n statics valuation valuation1
              (Value_const (Naked_immediate i)) Hfits Hadmits Hcall Hn
              Hfits1 Hnames Hkinds Hc1)
    as (Hv_n & Husable_n).
  assert (Husable_t : usable M statics valuation1 te1 tagged)
    by exact (Htag_usable te1 t_n tagged statics valuation1 Hfits1 Hkind_n
                Husable_n Htagged).
  assert (Hv_t : has_type M statics valuation1
                   (Value_const (Tagged_immediate i)) tagged).
  { apply (Htag t_n tagged statics valuation1 _ Htagged).
    exists i. split; [ reflexivity | exact Hv_n ]. }
  destruct (let_step_admitted F M Hkind Hadd Hequation te te1 te2 x k tagged
              statics valuation (Value_const (Tagged_immediate i)) Hfits
              Hfresh Hx Hk Husable_t Hvalid Hadmits Hv_t Heq)
    as (valuation' & Hextended & Hadmits' & Hvalued).
  exists valuation'.
  split; [ exact Hextended | ].
  split; [ exact Hadmits' | ].
  split; [ exact Hvalued | ].
  split.
  - exact (proj1 (Hkeeps te1 te2 (Name_var x) tagged k Hfits1
                    (proj1 Husable_t) Hk Hkind_x Heq)).
  - intros Hplain_te.
    exact (variable_defined_keeps_plain F M Hadd Hmild Hplain_kept Hplain te
             te1 te2 x k tagged Hfits Hplain_te Hfresh Hx (proj1 Husable_t)
             (Htag_plain k_n c t_n tagged Ht_n Htagged) Hk Heq).
Qed.

(* An environment made by calls passes over what the first passes
   over. *)
Lemma made_by_calls_keeps_passed_over (F : functions) (M : meaning F) :
  law_call_keeps_passed_over F M ->
  forall (base te : tenv F) (x : variable),
    made_by_calls F M base te -> passed_over M base x -> passed_over M te x.
Proof.
  intros Hkept base te x Hmade.
  induction Hmade as [ | te te' _ IH Hsame | te te' _ IH Hfits Hstep ];
    intros Hpassed.
  - exact Hpassed.
  - destruct Hsame as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsame).
    exact (Hsame x (IH Hpassed)).
  - exact (Hkept te te' x Hfits Hstep (IH Hpassed)).
Qed.

(* For a client: the variable of a [Let] of a simple is not answered
   for a simple of a term, in the environment of the body and in every
   later environment that has the invariant. *)
Lemma let_variable_not_answered (F : functions) (M : meaning F) :
  law_passed_over_made F M ->
  law_call_keeps_passed_over F M ->
  law_passed_over_not_answered F M ->
  forall (te te1 te2 later : tenv F) (s c s' c' : simple) (t t' : ty F)
    (x : variable) (k : flambda_kind) (statics : static_env)
    (valuation : env),
    fits M te ->
    admits M statics valuation te ->
    ~ knows M te (Name_var x) ->
    type_simple_in_term F te s (t, c) ->
    kind F t k ->
    add_variable F te x k te1 ->
    add_equation F te1 (Name_var x) t te2 ->
    made_by_calls F M te2 later ->
    fits M later ->
    type_simple_in_term F later s' (t', c') ->
    c' <> Var x.
Proof.
  intros Hmade Hkept Hnot te te1 te2 later s c s' c' t t' x k statics
    valuation Hfits Hadmits Hfresh Hs Hk Hx Hadd Hlater Hfits_later Hs'.
  exact (proj1 (Hnot later x Hfits_later
                  (made_by_calls_keeps_passed_over F M Hkept te2 later x
                     Hlater
                     (Hmade te te1 te2 s c t x k statics valuation Hfits
                        Hadmits Hfresh Hs Hk Hx Hadd)))
           s' c' t' Hs').
Qed.

(* ======================================================================== *)
(* The range of the numbers                                                 *)
(* ======================================================================== *)

(* THE RANGE. Simplify puts the simple that [type_simple_in_term]
   answers into the term that it builds (simplify/simplify_named.ml,
   lines 77 to 94; simplify/simplify_apply_cont_expr.ml, line 178). The
   numbers of that term must be in range: for a simple that is
   [simple_in_range] of the model (wellformed/FlambdaWellFormedSpec.v).
   [law_type_simple_in_term] gives it in an environment that admits a
   valuation in range, and nowhere else. The laws below give it in
   every environment that a walk makes from the first one by the
   definition of a variable and by the equation of a type that has the
   second predicate: an alias type of a simple in range, or a type that
   one of the creators below makes.

   What a library gives beside its meaning: when the numbers of an
   environment are in range, and when the numbers of a type are. No
   law says what the two predicates are. A witness is free to choose
   them narrow: a client knows that an environment or a type has its
   predicate only from the laws below.

   For the compiler, by a reading (not proved): both predicates are to
   be read as true of every environment and of every type, because no
   constant of the compiler is out of range. An immediate of a constant
   is a [Target_ocaml_int.t] (identifiers/int_ids.ml, lines 44 to 46).
   That type is abstract (numbers/target_ocaml_int.mli, line 21), so
   only the functions of its module make a value of it; the values are
   kept in an [int32] or an [int64] (numbers/target_ocaml_int.ml, lines
   19 to 22), and the functions are those of [One_bit_fewer] (lines 263
   to 265). The comment of [const_in_range] of the model
   (semantics/FlambdaPrimitiveLawsSpec.v) says how the other constants
   are kept in range. That each of these functions answers a number of
   its width has not been checked for this file.

   THE LAWS OF THE RANGE ARE LAWS OF BOUNDS. Their numbers are the
   integers of the model, and their test is a bound on an integer. THEY
   DO NOT GIVE THE FORM OF A NUMBER OF THE COMPILER. A
   [Target_ocaml_int.t] has one of three forms, one for each machine
   width (numbers/target_ocaml_int.ml, lines 19 to 22 and 272 to 275),
   and a number in the form of another width than that of the
   environment can be within the bounds. No law here keeps a library
   from holding such a number inside a type, or a prover from
   answering it. So the reading above is of the bounds only. A client
   that reads a number of the compiler by its form, and has no reading
   for the other two forms, owes the form by another way: the laws of
   the range do not pay it. *)
Record range_meaning (F : functions) : Type := {
  (* Every number that the environment holds is in range. *)
  env_numbers_in_range : tenv F -> Prop;
  (* Every number that the type names is in range. *)
  type_numbers_in_range : ty F -> Prop
}.

Arguments env_numbers_in_range {F} r te.
Arguments type_numbers_in_range {F} r t.

Section Range.

Variable F : functions.
Variable M : meaning F.
Variable R : range_meaning F.

(* The first environment holds no number out of range. *)
Definition law_range_create : Prop :=
  forall te : tenv F,
    create F te -> env_numbers_in_range R te.

(* A new variable brings no number. *)
Definition law_range_add_variable : Prop :=
  forall (te te' : tenv F) (x : variable) (k : flambda_kind),
    fits M te ->
    ~ knows M te (Name_var x) ->
    env_numbers_in_range R te ->
    add_variable F te x k te' ->
    env_numbers_in_range R te'.

(* An equation brings the numbers of its type only. It is stated in the
   domain of [law_add_equation]. *)
Definition law_range_add_equation : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F),
    fits M te ->
    equation_in_domain F M te n t ->
    type_fits M te t ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    add_equation F te n t te' ->
    env_numbers_in_range R te'.

(* THE LAW THAT A CLIENT USES. The simple answered for a simple of a
   term is in range, if the simple of the term is. *)
Definition law_range_type_simple_in_term : Prop :=
  forall (te : tenv F) (s c : simple) (t : ty F),
    fits M te ->
    env_numbers_in_range R te ->
    type_simple_in_term F te s (t, c) ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    FlambdaWellFormedSpec.simple_in_range c = true.

(* The alias type of a simple names the number of the simple only. *)
Definition law_range_alias_type_of : Prop :=
  forall (k : flambda_kind) (s : simple) (t : ty F),
    alias_type_of F k s t ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    type_numbers_in_range R t.

(* The canonical simple that is answered for a simple in range is in
   range. The field is [get_canonical_simple_exn] at the normal name
   mode, as the comment of the field says. *)
Definition law_range_get_canonical_simple : Prop :=
  forall (te : tenv F) (s c : simple),
    fits M te ->
    env_numbers_in_range R te ->
    get_canonical_simple F te s (Some c) ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    FlambdaWellFormedSpec.simple_in_range c = true.

(* ----- The creators: the numbers of the type made are in range. --------- *)

(* The unknown type and the bottom type name no number. *)
Definition law_range_unknown : Prop :=
  forall (k : flambda_kind) (t : ty F),
    unknown F k t -> type_numbers_in_range R t.

Definition law_range_bottom : Prop :=
  forall (k : flambda_kind) (t : ty F),
    bottom F k t -> type_numbers_in_range R t.

(* The type that a binder gives at a kind that is not the kind of
   values is the unknown type of the kind
   (types/grammar/more_type_creators.ml, lines 493 to 507). The law at
   the kind of values is [law_range_unknown_with_subkind_value], in the
   second record. *)
Definition law_range_unknown_with_subkind : Prop :=
  forall (w : width) (k : flambda_kind) (ps : param_subkind) (t : ty F),
    k <> Value ->
    unknown_with_subkind F w k ps t ->
    type_numbers_in_range R t.

(* The type of one number in range names that number only. *)
Definition law_range_this_tagged_immediate : Prop :=
  forall (i : Z) (t : ty F),
    this_tagged_immediate F i t ->
    FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i)) = true ->
    type_numbers_in_range R t.

Definition law_range_this_naked_immediate : Prop :=
  forall (i : Z) (t : ty F),
    this_naked_immediate F i t ->
    FlambdaWellFormedSpec.simple_in_range (Const (Naked_immediate i)) = true ->
    type_numbers_in_range R t.

(* The type of every tagged immediate names no number. Simplify gives
   it to the result of a sum or of a difference of two tagged
   immediates that it does not compute
   (simplify/simplify_binary_primitive.ml, lines 302 and 486). *)
Definition law_range_any_tagged_immediate : Prop :=
  forall t : ty F,
    any_tagged_immediate F t -> type_numbers_in_range R t.

(* The type of a set of naked immediates, each in range, names those
   numbers only. Simplify gives the type of the two booleans to the
   result of a comparison that it does not compute
   (simplify/simplify_binary_primitive.ml, lines 617 to 623 and 883 to
   889). *)
Definition law_range_these_naked_immediates : Prop :=
  forall (imms : list Z) (t : ty F),
    these_naked_immediates F imms t ->
    (forall i : Z,
       In i imms ->
       FlambdaWellFormedSpec.simple_in_range (Const (Naked_immediate i))
       = true) ->
    type_numbers_in_range R t.

(* The type of a set of tagged immediates, each in range, names those
   numbers only. The law is for every list: the empty one, a list of
   one number, and a list of two numbers or more. Simplify gives such
   a type to the result of an operation on two tagged immediates where
   it computes every result that the types of the arguments allow
   (simplify/simplify_binary_primitive.ml, lines 312 and 313;
   simplify/number_adjuncts.ml, line 288). *)
Definition law_range_these_tagged_immediates : Prop :=
  forall (imms : list Z) (t : ty F),
    these_tagged_immediates F imms t ->
    (forall i : Z,
       In i imms ->
       FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
       = true) ->
    type_numbers_in_range R t.

(* The type that [tagged_immediate_alias_to] makes for a variable has
   its numbers in range: it names the variable and no number. Simplify
   meets the type of the argument of [%untag_imm] with it
   (simplify/simplify_unary_primitive.ml, lines 170 to 186;
   simplify/simplify_common.ml, lines 56 to 72). With [law_meet_shape]
   and [law_range_meet], the numbers of the environment that
   [meet_shape] answers are in range ([meet_shape_in_range]). *)
Definition law_range_tagged_immediate_alias_to : Prop :=
  forall (u : variable) (t : ty F),
    tagged_immediate_alias_to F u t -> type_numbers_in_range R t.

(* The type that [tag_immediate] makes of the alias type of a simple in
   range has its numbers in range. Simplify gives it to the variable
   of [let x = %tag_imm n]; the type given is the type of n in a term
   (simplify/simplify_unary_primitive.ml, lines 208 to 216), which is
   the alias type of the simple answered
   ([law_type_simple_in_term_alias]), and that simple is in range
   ([law_range_type_simple_in_term]). THE LAW IS FOR AN ALIAS TYPE
   ONLY. For every type whose numbers are in range it is false of the
   model's witness (RangeNotEveryType.v, beside this file). *)
Definition law_range_tag_immediate : Prop :=
  forall (k : flambda_kind) (s : simple) (t tagged : ty F),
    alias_type_of F k s t ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    tag_immediate F t tagged ->
    type_numbers_in_range R tagged.

(* THE ANSWER OF A PROVER. Each number of a set that
   [meet_equals_tagged_immediates] answers is in range, for a type
   whose numbers are in range in an environment whose numbers are in
   range. Nothing is said of the answers [Need_meet] and [Invalid].
   Simplify computes the results of an operation on two tagged
   immediates from the sets that this prover answers for the types of
   the two arguments (simplify/simplify_binary_primitive.ml, lines 140
   and 141; simplify/number_adjuncts.ml, line 284). A client needs the
   range where Simplify compares two such numbers without sign
   (simplify/number_adjuncts.ml, lines 187 to 197 and 213 to 216).
   The test is the one of the other laws of the range. For a tagged
   immediate it is the model's test of an integer of the width of
   tagged immediates ([tagged_immediate_in_range], below).
   THE LAW IS OF THE BOUND OF EACH NUMBER ANSWERED, NOT OF ITS FORM.
   Simplify adds and subtracts the numbers answered in the form in
   which the prover answers them: the sum has the form of its two
   arguments (numbers/target_ocaml_int.ml, lines 452 to 472). The law
   does not say which form that is. The same holds of the law of
   [prove_equals_tagged_immediates]. *)
Definition law_range_meet_equals_tagged_immediates : Prop :=
  forall (te : tenv F) (t : ty F) (imms : list Z),
    fits M te ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    meet_equals_tagged_immediates F te t (Known_result imms) ->
    forall i : Z,
      In i imms ->
      FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
      = true.

(* The same for the prover that answers a proof or nothing. Simplify
   calls it for the index of a load from an array
   (simplify/simplify_binary_primitive.ml, line 1063). *)
Definition law_range_prove_equals_tagged_immediates : Prop :=
  forall (te : tenv F) (t : ty F) (imms : list Z),
    fits M te ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    prove_equals_tagged_immediates F te t (Proved imms) ->
    forall i : Z,
      In i imms ->
      FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
      = true.

End Range.

(* The laws of the range. They are not in the slices, and the slices
   do not depend on them. *)
Record range_laws (F : functions) (M : meaning F) (R : range_meaning F)
    : Prop := {
  range_create : law_range_create F R;
  range_add_variable : law_range_add_variable F M R;
  range_add_equation : law_range_add_equation F M R;
  range_type_simple_in_term : law_range_type_simple_in_term F M R;
  range_alias_type_of : law_range_alias_type_of F R;
  range_get_canonical_simple : law_range_get_canonical_simple F M R;
  range_unknown : law_range_unknown F R;
  range_bottom : law_range_bottom F R;
  range_unknown_with_subkind : law_range_unknown_with_subkind F R;
  range_this_tagged_immediate : law_range_this_tagged_immediate F R;
  range_this_naked_immediate : law_range_this_naked_immediate F R;
  range_any_tagged_immediate : law_range_any_tagged_immediate F R;
  range_these_naked_immediates : law_range_these_naked_immediates F R;
  range_these_tagged_immediates : law_range_these_tagged_immediates F R;
  range_meet_equals_tagged_immediates :
    law_range_meet_equals_tagged_immediates F M R;
  range_prove_equals_tagged_immediates :
    law_range_prove_equals_tagged_immediates F M R;
  range_tagged_immediate_alias_to :
    law_range_tagged_immediate_alias_to F R;
  range_tag_immediate : law_range_tag_immediate F R
}.

(* The test of the laws of the range, for a tagged immediate, is the
   model's test of an integer of the width of tagged immediates: 63
   bits (semantics/FlambdaPrimitiveSpec.v, [in_range] and [int_width];
   deprecated/simplify/FlambdaSimplifyArithSpec.v names that width
   [tagged_width]). The test is of the integer: it does not read the
   form of a number of the compiler. *)
Lemma tagged_immediate_in_range (i : Z) :
  FlambdaWellFormedSpec.simple_in_range (Const (Tagged_immediate i))
  = FlambdaPrimitiveSpec.in_range
      (FlambdaPrimitiveSpec.int_width Standard_tagged_immediate) i.
Proof. reflexivity. Qed.

(* For a client: the walk through the [Let] of a simple keeps the
   numbers of the environment in range, and the simple that goes into
   the term built is in range. *)
Lemma let_of_simple_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  range_laws F M R ->
  forall (te te1 te2 : tenv F) (s c : simple) (t : ty F) (x : variable)
    (k : flambda_kind),
    fits M te ->
    env_numbers_in_range R te ->
    ~ knows M te (Name_var x) ->
    type_simple_in_term F te s (t, c) ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    add_variable F te x k te1 ->
    fits M te1 ->
    equation_in_domain F M te1 (Name_var x) t ->
    type_fits M te1 t ->
    alias_type_of F k c t ->
    add_equation F te1 (Name_var x) t te2 ->
    FlambdaWellFormedSpec.simple_in_range c = true
    /\ env_numbers_in_range R te2.
Proof.
  intros Hrange te te1 te2 s c t x k Hfits Hte Hfresh Hterm Hs Hx Hfits1
    Hdomain Htype Halias Hadd.
  pose proof (range_type_simple_in_term F M R Hrange te s c t Hfits Hte
                Hterm Hs)
    as Hc.
  split; [ exact Hc | ].
  exact (range_add_equation F M R Hrange te1 te2 (Name_var x) t Hfits1
           Hdomain Htype
           (range_add_variable F M R Hrange te te1 x k Hfits Hfresh Hte Hx)
           (range_alias_type_of F M R Hrange k c t Halias Hc) Hadd).
Qed.

(* For a client: the range crosses [let x = %tag_imm n]. An equation,
   in the domain of [law_add_equation], of the type that
   [tag_immediate] makes of the alias type of a simple in range keeps
   the numbers of the environment in range. *)
Lemma tag_immediate_equation_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  range_laws F M R ->
  forall (te te' : tenv F) (n : name) (k : flambda_kind) (s : simple)
    (t tagged : ty F),
    fits M te ->
    equation_in_domain F M te n tagged ->
    type_fits M te tagged ->
    env_numbers_in_range R te ->
    alias_type_of F k s t ->
    FlambdaWellFormedSpec.simple_in_range s = true ->
    tag_immediate F t tagged ->
    add_equation F te n tagged te' ->
    env_numbers_in_range R te'.
Proof.
  intros Hrange te te' n k s t tagged Hfits Hdomain Htype Hte Halias Hs
    Htagged Hadd.
  exact (range_add_equation F M R Hrange te te' n tagged Hfits Hdomain Htype
           Hte
           (range_tag_immediate F M R Hrange k s t tagged Halias Hs Htagged)
           Hadd).
Qed.

(* ======================================================================== *)
(* The range of the numbers, for a continuation and its uses                *)
(* ======================================================================== *)

(* THE SECOND RECORD. Simplify, at a continuation and its uses, calls
   more functions that answer an environment or a type that the walk
   keeps (simplify-port/lead/d18/TYPES-CALLS-OF-CLASS-B-AND-C-1.tsv,
   the lead's table, read at d61b54f41d). The laws below say that the
   two predicates hold of what they answer.

   No law is stated for [add_definitions_of_params] and for
   [find_params]: the laws of the slices say that the first is made of
   calls of [add_variable] and the second of calls of [find], so the
   two lemmas after the record give their range.

   Where the join points are off and a continuation has two uses or
   more, Simplify makes no join: it calls
   [add_parameters_with_unknown_types], which is not
   [add_definitions_of_params]. For each parameter in order it calls
   [unknown_with_subkind], [kind], [add_variable] and [add_equation]
   (simplify/join_points.ml, lines 402 to 423;
   simplify/env/downwards_env.ml, lines 422 to 426 and 488 to 524).
   These are steps of the first
   record, with the law of the binder's type below
   ([binder_type_in_range]); [parameters_with_unknown_types_in_range]
   is a lemma for the sequence. *)
Section Second_range.

Variable F : functions.
Variable M : meaning F.
Variable R : range_meaning F.

(* A new scope, the scope of the current level raised, and another code
   age relation keep the numbers of an environment in range. *)
Definition law_range_increment_scope : Prop :=
  forall te te' : tenv F,
    fits M te ->
    env_numbers_in_range R te ->
    increment_scope F te te' ->
    env_numbers_in_range R te'.

Definition law_range_bump_current_level_scope : Prop :=
  forall te te' : tenv F,
    fits M te ->
    env_numbers_in_range R te ->
    bump_current_level_scope F te te' ->
    env_numbers_in_range R te'.

Definition law_range_with_code_age_relation : Prop :=
  forall (te te' : tenv F) (ages : code_ages F),
    fits M te ->
    env_numbers_in_range R te ->
    with_code_age_relation F te ages te' ->
    env_numbers_in_range R te'.

(* The extension with no equation keeps them. Simplify adds it after a
   join of one use, which reports no variable
   (simplify/join_points.ml, lines 96 to 128). *)
Definition law_range_add_env_extension_empty : Prop :=
  forall te te' : tenv F,
    fits M te ->
    env_numbers_in_range R te ->
    add_env_extension F te [] te' ->
    env_numbers_in_range R te'.

(* The type that a binder gives at the kind of values, whatever the
   binder states, has its numbers in range. With
   [law_range_unknown_with_subkind] this is the type of a binder at
   every kind ([binder_type_in_range]). Simplify gives such a type to a
   parameter where it makes no join, and meets it with the type of the
   argument at a use (simplify/join_points.ml, lines 286 to 302;
   simplify/env/continuation_uses_env.ml, lines 75 to 88). *)
Definition law_range_unknown_with_subkind_value : Prop :=
  forall (w : width) (ps : param_subkind) (t : ty F),
    unknown_with_subkind F w Value ps t -> type_numbers_in_range R t.

(* A meet of two types whose numbers are in range, that answers an
   environment: the numbers of the environment and of the type
   answered are in range. Simplify keeps both at a use of a
   continuation, and keeps the environment at an arm of a [Switch].
   Where the meet answers bottom it answers no environment and no
   type, and no law is needed.
   THE ORDER OF THE TWO TYPES is not the same at the three calls:
   - where a use is recorded, the type of the argument is the first
     and the type that the binder gives is the second
     (simplify/env/continuation_uses_env.ml, lines 82 to 88);
   - where the parameters get their types in the environment of a use,
     the type that the binder gives is the first and the type of the
     argument is the second (simplify/join_points.ml, lines 294 to
     301);
   - at an arm of a [Switch], the type of the scrutinee is the first
     and the type of one naked immediate is the second
     (simplify/simplify_switch_expr.ml, lines 1058 to 1061).
   The law asks the same of the two types, so it holds for each order.
   No law says that the meet answers the same for the two orders.
   THIS LAW HAS NO DOMAIN. The laws of the values of the meet have one
   because the compiler's n-way meet may lose a value outside it. The
   range is not of the values: for the compiler, by the reading at
   [range_meaning], both predicates hold of every environment and of
   every type. *)
Definition law_range_meet : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t1 ->
    type_numbers_in_range R t2 ->
    meet F te t1 t2 (Ok (t, te')) ->
    env_numbers_in_range R te' /\ type_numbers_in_range R t.

(* The type found for a name has its numbers in range. *)
Definition law_range_find : Prop :=
  forall (te : tenv F) (n : name) (k : option flambda_kind) (t : ty F),
    fits M te ->
    env_numbers_in_range R te ->
    find F te n k t ->
    type_numbers_in_range R t.

(* The join of one use, of a fork and a use that have the invariant
   and whose numbers are in range: the numbers of the answer are in
   range.

   THIS LAW HAS NO DOMAIN, for the reason of [law_range_meet]: the
   range is not of the values. It asks nothing of the identifier of
   the use, and it does not ask that the use is joinable with the fork
   in the context. The model's join, given one use, calls no join of
   types: a name of the use goes to the fork with the type that the
   use has for it, or with the alias type of its canonical element in
   the use, through the meet (types/join/FlambdaJoinEnv.v,
   [cut_and_n_way_join_with_analysis]). The compiler's join was not
   read for this law. *)
(* CR-someday mshinwell: A join of two uses or more has no law of the
   range: there the join of types is called. *)
Definition law_range_join_one_use_no_domain : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F),
    fits M fork ->
    fits M use ->
    env_numbers_in_range R fork ->
    env_numbers_in_range R use ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    env_numbers_in_range R te'.

(* The same, with the premises of the laws of the values of the join
   of one use: the inputs fit, and the join is in its domain. THIS
   STATEMENT IS IN NO RECORD: it follows from the law above
   ([range_join_one_use_holds]). A client that has the premises of the
   laws of the values may take either. *)
Definition law_range_join_one_use : Prop :=
  forall (fork te' use : tenv F) (context : join_context F) (id : use_id F)
    (a : analysis F),
    join_inputs_fit F M fork context [(use, id)] ->
    join_in_domain F M fork [(use, id)] ->
    env_numbers_in_range R fork ->
    env_numbers_in_range R use ->
    cut_and_n_way_join F fork context [(use, id)] (te', Some a) ->
    env_numbers_in_range R te'.

End Second_range.

(* The laws of the range for a continuation and its uses: those of the
   first record, and eight more. *)
Record second_range_laws (F : functions) (M : meaning F)
    (R : range_meaning F) : Prop := {
  second_range_first : range_laws F M R;
  range_increment_scope : law_range_increment_scope F M R;
  range_bump_current_level_scope : law_range_bump_current_level_scope F M R;
  range_with_code_age_relation : law_range_with_code_age_relation F M R;
  range_add_env_extension_empty : law_range_add_env_extension_empty F M R;
  range_unknown_with_subkind_value :
    law_range_unknown_with_subkind_value F R;
  range_meet : law_range_meet F M R;
  range_find : law_range_find F M R;
  range_join_one_use : law_range_join_one_use_no_domain F M R
}.

(* For a client: the second record gives the statement of the range
   for the join of one use in its domain. The premises that the law
   does not ask are dropped. *)
Lemma range_join_one_use_holds (F : functions) (M : meaning F)
    (R : range_meaning F) :
  second_range_laws F M R -> law_range_join_one_use F M R.
Proof.
  intros Hsecond fork te' use context id a (Hfork & _ & Huses) _ Hrange_fork
    Hrange_use Hcall.
  exact (range_join_one_use F M R Hsecond fork te' use context id a Hfork
           (proj1 (Huses use id (or_introl eq_refl))) Hrange_fork Hrange_use
           Hcall).
Qed.

(* For a client: the range crosses [let u = %untag_imm o]. Where the
   numbers of an environment and of a type are in range, and
   [meet_shape] of that environment, that type and the type that
   [tagged_immediate_alias_to] makes for a variable answers an
   environment, the numbers of the environment answered are in range.
   The law of the meet is in the second record, and the law of the
   type made is in the first: the lemma takes the laws one by one,
   and not a record. *)
Lemma meet_shape_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  law_meet_shape F ->
  law_range_meet F M R ->
  law_range_tagged_immediate_alias_to F R ->
  forall (te te' : tenv F) (t shape : ty F) (u : variable),
    fits M te ->
    type_fits M te t ->
    type_fits M te shape ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    tagged_immediate_alias_to F u shape ->
    meet_shape F te t shape (Ok te') ->
    env_numbers_in_range R te'.
Proof.
  intros Hshape Hmeet Hmade te te' t shape u Hfits Ht Hs Hte Hrange_t Hu
    Hanswer.
  destruct (proj1 (Hshape te t shape) te' Hanswer) as (t' & Hcall).
  exact (proj1
           (Hmeet te te' t shape t' Hfits Ht Hs Hte Hrange_t
              (Hmade u shape Hu) Hcall)).
Qed.

(* For a client: the type that a binder gives has its numbers in range,
   at every kind and whatever the binder states. *)
Lemma binder_type_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  second_range_laws F M R ->
  forall (w : width) (k : flambda_kind) (ps : param_subkind) (t : ty F),
    unknown_with_subkind F w k ps t -> type_numbers_in_range R t.
Proof.
  intros Hsecond w k ps t Ht.
  destruct k as [ | number | | ].
  - exact (range_unknown_with_subkind_value F M R Hsecond w ps t Ht).
  - apply (range_unknown_with_subkind F M R (second_range_first F M R Hsecond)
             w (Naked_number number) ps t);
      [ discriminate | exact Ht ].
  - apply (range_unknown_with_subkind F M R (second_range_first F M R Hsecond)
             w Region ps t);
      [ discriminate | exact Ht ].
  - apply (range_unknown_with_subkind F M R (second_range_first F M R Hsecond)
             w Rec_info ps t);
      [ discriminate | exact Ht ].
Qed.

(* For a client: a parameter is defined and gets the type that its
   binder gives. The environment answered has the invariant and its
   numbers in range, and has one name more, the parameter. *)
Lemma parameter_with_unknown_type_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  first_class_slice F M ->
  second_range_laws F M R ->
  forall (te te1 te2 : tenv F) (x : variable) (k : flambda_kind)
    (ps : param_subkind) (t : ty F),
    fits M te ->
    env_numbers_in_range R te ->
    ~ knows M te (Name_var x) ->
    unknown_with_subkind F (target_width M) k ps t ->
    add_variable F te x k te1 ->
    add_equation F te1 (Name_var x) t te2 ->
    fits M te2
    /\ env_numbers_in_range R te2
    /\ forall n : name, knows M te2 n -> n = Name_var x \/ knows M te n.
Proof.
  intros Hclass Hsecond te te1 te2 x k ps t Hfits Hrange Hfresh Ht Hx Hadd.
  pose proof (second_range_first F M R Hsecond) as Hfirst.
  destruct (class_kind_returns F M Hclass t) as (k' & Hk).
  pose proof (proj1 (class_more_creators_kind F M Hclass k' t Hk)
                (target_width M) k ps Ht)
    as Heq.
  subst k'.
  destruct (class_add_variable F M Hclass te te1 x k empty_static_env []
              (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh Hx)
    as (Hfits1 & _ & Hkind_in & _).
  assert (Htype : type_fits M te1 t)
    by exact (proj1
                (proj1
                   (class_more_creators_usable F M Hclass te1
                      empty_static_env [] Hfits1)
                   k ps t Ht)).
  assert (Hdomain : equation_in_domain F M te1 (Name_var x) t).
  { left. exists x, k. split; [ reflexivity | ].
    split; [ | exact Hk ].
    exact (Untyped_defined F M te te1 x k Hfits Hfresh Hx). }
  split; [ | split ].
  - exact (proj1 (class_add_equation_keeps F M Hclass te1 te2 (Name_var x) t
                    k Hfits1 Htype Hk Hkind_in Hadd)).
  - exact (range_add_equation F M R Hfirst te1 te2 (Name_var x) t Hfits1
             Hdomain Htype
             (range_add_variable F M R Hfirst te te1 x k Hfits Hfresh Hrange
                Hx)
             (binder_type_in_range F M R Hsecond _ k ps t Ht) Hadd).
  - exact (proj1 (class_new_variable_equation F M Hclass te te1 te2 x k t
                    Hfits Hfresh Hx Htype Hk Hadd)).
Qed.

(* The parameters, each with its kind and what its binder states, are
   defined one after the other, and each gets the type that its binder
   gives at the width of the witness: what
   [add_parameters_with_unknown_types] of Simplify does. *)
Fixpoint binder_types_given (F : functions) (M : meaning F) (te : tenv F)
    (params : list (variable * flambda_kind * param_subkind)) (te' : tenv F)
    : Prop :=
  match params with
  | [] => te' = te
  | param :: params =>
    exists (t : ty F) (te1 te2 : tenv F),
      unknown_with_subkind F (target_width M) (snd (fst param)) (snd param) t
      /\ add_variable F te (fst (fst param)) (snd (fst param)) te1
      /\ add_equation F te1 (Name_var (fst (fst param))) t te2
      /\ binder_types_given F M te2 params te'
  end.

(* For a client: that sequence, where the parameters are distinct and
   the environment has none of them, keeps the invariant and the
   numbers of the environment in range. *)
Lemma parameters_with_unknown_types_in_range (F : functions)
    (M : meaning F) (R : range_meaning F) :
  first_class_slice F M ->
  second_range_laws F M R ->
  forall (params : list (variable * flambda_kind * param_subkind))
    (te te' : tenv F),
    fits M te ->
    env_numbers_in_range R te ->
    NoDup (map (fun param => fst (fst param)) params) ->
    (forall param : variable * flambda_kind * param_subkind,
       In param params -> ~ knows M te (Name_var (fst (fst param)))) ->
    binder_types_given F M te params te' ->
    fits M te' /\ env_numbers_in_range R te'.
Proof.
  intros Hclass Hsecond params.
  induction params as [ | [[x k] ps] params IH ];
    intros te te' Hfits Hrange Hnodup Hfresh Hgiven.
  - cbn in Hgiven. subst te'. split; assumption.
  - cbn in Hgiven. destruct Hgiven as (t & te1 & te2 & Ht & Hx & Hadd & Hrest).
    cbn in Hnodup. inversion Hnodup as [ | x' rest Hnotin Hnodup' ]; subst.
    destruct (parameter_with_unknown_type_in_range F M R Hclass Hsecond te
                te1 te2 x k ps t Hfits Hrange
                (Hfresh (x, k, ps) (or_introl eq_refl)) Ht Hx Hadd)
      as (Hfits2 & Hrange2 & Hnames).
    apply (IH te2 te' Hfits2 Hrange2 Hnodup'); [ | exact Hrest ].
    intros param Hin Hknows.
    destruct (Hnames _ Hknows) as [Heq | Hbefore].
    + injection Heq as Heq. apply Hnotin. rewrite <- Heq.
      exact (in_map (fun param => fst (fst param)) params param Hin).
    + exact (Hfresh param (or_intror Hin) Hbefore).
Qed.

(* For a client: the parameters defined one after the other, where
   they are distinct and the environment has none of them, keep the
   numbers of the environment in range. The premises are those of
   [variables_added_keeps]. *)
Lemma variables_added_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  law_range_add_variable F M R ->
  forall (params : list (variable * flambda_kind)) (te te' : tenv F),
    fits M te ->
    NoDup (map fst params) ->
    (forall param : variable * flambda_kind,
       In param params -> ~ knows M te (Name_var (fst param))) ->
    env_numbers_in_range R te ->
    variables_added F te params te' ->
    env_numbers_in_range R te'.
Proof.
  intros Hadd Hnames Hrange params.
  induction params as [ | [x k] params IH ];
    intros te te' Hfits Hnodup Hfresh Hte Hadded.
  - cbn in Hadded. subst te'. exact Hte.
  - cbn in Hadded. destruct Hadded as (te1 & Hx & Hrest).
    cbn in Hnodup. inversion Hnodup as [ | x' rest Hnotin Hnodup' ]; subst.
    pose proof (Hfresh (x, k) (or_introl eq_refl)) as Hfresh_x.
    destruct (Hadd te te1 x k empty_static_env []
                (Value_const (Tagged_immediate 0%Z)) Hfits Hfresh_x Hx)
      as (Hfits1 & _).
    destruct (Hnames te te1 x k Hx) as (Honly_names1 & _).
    apply (IH te1 te' Hfits1 Hnodup').
    + intros param Hin Hknows.
      destruct (Honly_names1 _ Hknows) as [Heq | Hbefore].
      * injection Heq as Heq. apply Hnotin. rewrite <- Heq.
        exact (in_map fst params param Hin).
      * exact (Hfresh param (or_intror Hin) Hbefore).
    + exact (Hrange te te1 x k Hfits Hfresh_x Hte Hx).
    + exact Hrest.
Qed.

(* So [add_definitions_of_params] keeps the numbers of the environment
   in range. *)
Lemma parameters_defined_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  law_add_variable F M ->
  law_add_variable_names F M ->
  law_add_definitions_of_params F ->
  law_range_add_variable F M R ->
  forall (params : list (variable * flambda_kind)) (te te' : tenv F),
    fits M te ->
    NoDup (map fst params) ->
    (forall param : variable * flambda_kind,
       In param params -> ~ knows M te (Name_var (fst param))) ->
    env_numbers_in_range R te ->
    add_definitions_of_params F te params te' ->
    env_numbers_in_range R te'.
Proof.
  intros Hadd Hnames Hparams Hrange params te te' Hfits Hnodup Hfresh Hte
    Hcall.
  exact (variables_added_in_range F M R Hadd Hnames Hrange params te te'
           Hfits Hnodup Hfresh Hte (Hparams te te' params Hcall)).
Qed.

(* For a client: each type that [find_params] answers has its numbers
   in range. *)
Lemma found_for_parameters_in_range (F : functions) (M : meaning F)
    (R : range_meaning F) :
  law_find_params F ->
  law_range_find F M R ->
  forall (te : tenv F) (params : list (variable * flambda_kind))
    (ts : list (ty F)),
    fits M te ->
    env_numbers_in_range R te ->
    find_params F te params ts ->
    Forall (type_numbers_in_range R) ts.
Proof.
  intros Hparams Hfind te params ts Hfits Hte Hcall.
  pose proof (Hparams te params ts Hcall) as Hfound.
  clear Hcall.
  induction Hfound as [ | param t params ts Hone _ IH ];
    [ constructor | constructor; [ | exact IH ] ].
  exact (Hfind te (Name_var (fst param)) (Some (snd param)) t Hfits Hte
           Hone).
Qed.

End Contract.
