(* The domain of the meet: flat types, mild types and plain
   environments, for the model of the types.

   The contract of the types (TypesContractDraft17Spec.v, the comment
   PLAIN AND MILD) says them in words. Here each is a function to
   [bool] on the types and the environments of the model.

   - [flat]: an alias type; or a type with no name in it and at most
     one type inside it.
   - [mild]: a type with no extension, no variable of [Is_int] or of a
     tag, and no relation.
   - [plain_env]: every type that the environment has for a name, and
     every equation of its levels, is flat. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv.
Import ListNotations.

(* ======================================================================== *)
(* Flat types                                                               *)
(* ======================================================================== *)

(* A head of naked immediates that names no relation. *)
Definition no_relation (head : head_of_kind_naked_immediate) : bool :=
  match inverse_relations head with
  | [] => true
  | _ :: _ => false
  end.

(* A type of naked immediates with no name in it: unknown, bottom, a
   set of numbers, or one number, which is an alias to a constant. *)
Definition bare_naked_immediate (t : flambda_type) : bool :=
  match t with
  | Type_naked_immediate (Unknown | Bottom) => true
  | Type_naked_immediate (Ok (Equals (Const _))) => true
  | Type_naked_immediate (Ok (Equals (Var _ | Symbol _))) => true
  | Type_naked_immediate (Ok (No_alias head)) => no_relation head
  | Type_value _ | Type_naked_number _ _ | Type_rec_info _ | Type_region _ =>
    false
  end.

(* A value that is not null: a variant with no block, no variable and
   no extension, whose immediates are unknown or have no name; or a
   boxed number whose contents are unknown. *)
Definition flat_non_null (head : head_of_kind_value_non_null) : bool :=
  match head with
  | Variant None immediates None (Or_unknown.Known blocks) No_extensions _ =>
    row_like_for_blocks_is_bottom blocks
    && match immediates with
       | Or_unknown.Unknown => true
       | Or_unknown.Known t => bare_naked_immediate t
       end
  | Variant _ _ _ _ _ _ => false
  | Boxed_number _ contents _ => is_obviously_unknown contents
  | Mutable_block _ | Closures _ _ | String _ => false
  end.

(* A head of kind value: nothing is known of the value that is not
   null, or there is none, and no variable holds whether it is null;
   or the value is not null and is as [flat_non_null] says. *)
Definition flat_head_of_kind_value (head : head_of_kind_value) : bool :=
  match head with
  | Head_of_kind_value (Unknown | Bottom) (Not_null | Maybe_null None) =>
    true
  | Head_of_kind_value (Unknown | Bottom) (Maybe_null (Some _)) => false
  | Head_of_kind_value (Ok head) Not_null => flat_non_null head
  | Head_of_kind_value (Ok _) (Maybe_null _) => false
  end.

(* A flat type. Every type of a naked number that is not an immediate,
   of [Rec_info] and of [Region] is flat: such a type has no type
   inside it and no name but that of an alias. *)
Definition flat (t : flambda_type) : bool :=
  match t with
  | Type_value (Unknown | Bottom | Ok (Equals _)) => true
  | Type_value (Ok (No_alias head)) => flat_head_of_kind_value head
  | Type_naked_immediate (Unknown | Bottom | Ok (Equals _)) => true
  | Type_naked_immediate (Ok (No_alias head)) => no_relation head
  | Type_naked_number _ _ | Type_rec_info _ | Type_region _ => true
  end.

(* ======================================================================== *)
(* Mild types                                                               *)
(* ======================================================================== *)

Definition no_equation (extension : env_extension) : bool :=
  match extension with
  | Env_extension [] => true
  | Env_extension (_ :: _) => false
  end.

Definition no_variable (x : option variable) : bool :=
  match x with
  | None => true
  | Some _ => false
  end.

(* The two arguments stand for the functions being defined below. *)
Definition mild_block_case (mild : flambda_type -> bool)
    (no_equation : env_extension -> bool) (case : row_like_block_case)
    : bool :=
  forallb mild (case_maps_to case) && no_equation (case_env_extension case).

(* A mild type: at every depth no extension of a variant has a place,
   the extension of every case has no equation, no variant has a
   variable of [Is_int] or of its tag, and no head of naked immediates
   names a relation. A variable that holds whether a value is null is
   let be. *)
Fixpoint mild (t : flambda_type) : bool :=
  match t with
  | Type_value (Ok (No_alias head)) => mild_head_of_kind_value head
  | Type_value (Unknown | Bottom | Ok (Equals _)) => true
  | Type_naked_immediate (Ok (No_alias head)) => no_relation head
  | Type_naked_immediate (Unknown | Bottom | Ok (Equals _)) => true
  | Type_naked_number _ _ | Type_rec_info _ | Type_region _ => true
  end

with mild_head_of_kind_value (head : head_of_kind_value) : bool :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => mild_head_of_kind_value_non_null head
    | Unknown | Bottom => true
    end
  end

with mild_head_of_kind_value_non_null (head : head_of_kind_value_non_null)
    : bool :=
  match head with
  | Variant is_int immediates get_tag blocks extensions _ =>
    no_variable is_int
    && match immediates with
       | Or_unknown.Known ty => mild ty
       | Or_unknown.Unknown => true
       end
    && no_variable get_tag
    && match blocks with
       | Or_unknown.Known blocks => mild_row_like_for_blocks blocks
       | Or_unknown.Unknown => true
       end
    && match extensions with
       | No_extensions => true
       | Ext _ _ => false
       end
  | Mutable_block _ | String _ => true
  | Boxed_number _ contents _ => mild contents
  | Closures by_function_slot _ => mild_row_like_for_closures by_function_slot
  end

with mild_row_like_for_blocks (blocks : row_like_for_blocks) : bool :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    forallb
      (fun case =>
         match snd case with
         | Or_unknown.Known case =>
           mild_block_case mild mild_env_extension case
         | Or_unknown.Unknown => true
         end)
      known_tags
    && match other_tags with
       | Or_bottom.Ok case => mild_block_case mild mild_env_extension case
       | Or_bottom.Bottom => true
       end
  end

with mild_row_like_for_closures (closures : row_like_for_closures) : bool :=
  match closures with
  | Row_like_for_closures known_closures =>
    forallb
      (fun case =>
         mild_closures_entry (case_maps_to (snd case))
         && mild_env_extension (case_env_extension (snd case)))
      known_closures
  end

with mild_closures_entry (entry : closures_entry) : bool :=
  match entry with
  | Closures_entry _ closure_types value_slot_types =>
    forallb (fun binding => mild (snd binding)) closure_types
    && forallb (fun binding => mild (snd binding)) value_slot_types
  end

with mild_env_extension (extension : env_extension) : bool :=
  match extension with
  | Env_extension equations =>
    match equations with
    | [] => true
    | _ :: _ => false
    end
    && forallb (fun binding => mild (snd binding)) equations
  end.

(* ======================================================================== *)
(* Plain environments                                                       *)
(* ======================================================================== *)

(* Every equation of a level is of a flat type. *)
Definition flat_level (one_level : Typing_env.One_level.t) : bool :=
  forallb (fun equation : name * flambda_type => flat (snd equation))
    (Typing_env_level.equations (Typing_env.One_level.level one_level)).

(* A plain environment: every type that it has for a name is flat, and
   so is every equation of its levels. The types of the names are a
   list in which a later type for a name stands before the earlier
   ones; each type of the list is asked to be flat, and not only the
   first for each name. *)
Definition plain_env (tenv : Typing_env.t) : bool :=
  forallb
    (fun binding : name * (flambda_type * Binding_time.With_name_mode.t) =>
       flat (fst (snd binding)))
    (Typing_env.names_to_types tenv)
  && forallb flat_level
       (Typing_env.current_level tenv :: Typing_env.prev_levels tenv).
