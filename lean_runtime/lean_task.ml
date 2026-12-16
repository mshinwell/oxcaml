(******************************************************************************
 *                                   OxCaml                                   *
 *                                Jane Street                                 *
 * -------------------------------------------------------------------------- *
 *                             Apache License 2.0                             *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Parts of this file are derived from Lean 4, which is                       *
 * Copyright (c) Microsoft Corporation, Lean FRO, LLC, Amazon.com, Inc. or    *
 * its affiliates, and other contributors, and is released under the Apache   *
 * License, Version 2.0. Those parts have been modified.                      *
 *                                                                            *
 * Licensed under the Apache License, Version 2.0 (the "License"); you may    *
 * not use this file except in compliance with the License. You may obtain a  *
 * copy of the License in the file LICENSE in this directory, or at           *
 *                                                                            *
 *     http://www.apache.org/licenses/LICENSE-2.0                             *
 *                                                                            *
 * Unless required by applicable law or agreed to in writing, software        *
 * distributed under the License is distributed on an "AS IS" BASIS, WITHOUT  *
 * WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the   *
 * License for the specific language governing permissions and limitations    *
 * under the License.                                                         *
 ******************************************************************************)

(** Lean's tasks, run by a pool of domains.

    This follows the task manager of Lean's runtime. A task is a cell whose
    state changes atomically; the scheduler's state is one immutable record
    behind an [Atomic.t]; mutexes and condition variables are only used to
    sleep. Everything that the domains of the pool share is therefore of a type
    that crosses portability and contention, and the type checker checks this
    file against data races, the Lean values that it carries excepted: those are
    of type [Lean_share.t], which is where their own safety is argued.

    Waiting for a task ([Task.get]) from inside the pool must not starve it. A
    task that nothing has started is run by the domain that waits for it.
    Otherwise the domain sleeps, and, as in Lean, the pool may run one more
    worker while it does. *)

type value = Lean_share.t

type job =
  | Run of value  (** A closure to apply to [()]. *)
  | Map of
      { f : value;
        source : cell;
        io : bool
      }  (** [f] applied to the value of [source], which has finished. *)
  | Bind of
      { f : value;
        source : cell;
        io : bool
      }  (** The same, where [f] returns a task to wait for. *)
  | Forward of cell  (** The value of a task that has finished. *)

and stage =
  | Waiting of job
      (** In a queue, or the task that it depends on is not finished. *)
  | Running
  | Promised  (** Finished by resolving a promise. *)

and state =
  | Done of value
  | Failed of value  (** The exception that the task raised. *)
  | Pending of
      { stage : stage;
        dependents : cell list
            (** The tasks to start when this one finishes, last first. *)
      }

and cell =
  { mutable mark : Lean_mark.t; [@atomic] [@warning "-unused-field"]
        (** The first field, where [Lean_share] looks for it: only the task of
            [Task.pure] is ever not shared. Nothing here reads it. *)
    mutable state : state; [@atomic]
    mutable canceled : bool; [@atomic]
    priority : int
  }

type 'a t = cell

(* Priorities, as in Lean: the queues of the pool, then tasks that get a domain
   of their own, and tasks that run where the task that they depend on
   finishes. *)

let max_priority = 8

let dedicated = max_priority + 1

let synchronous = -1

let priority_of_nat (priority : Obj.t) =
  if Obj.is_int priority && (Obj.obj priority : int) <= max_priority
  then max 0 (Obj.obj priority : int)
  else dedicated

(* The scheduler *)

type queue =
  { front : cell list;
    back : cell list
  }

type scheduler =
  { queues : queue list;  (** By priority, the highest first. *)
    queued : int;
    workers : int;  (** The domains of the pool. *)
    idle : int;  (** Those not running a task. *)
    blocked : int;  (** Those waiting, inside a task, for another task. *)
    dedicated_running : int;
    worker_limit : int;
        (** No more domains than this are made for the pool, whatever happens.
        *)
    shutting_down : bool
  }

(** The number of workers that may run tasks at once: [LEAN_NUM_THREADS], or one
    fewer than the processors, the main domain being one more. *)
let max_workers =
  match Option.bind (Sys.getenv_opt "LEAN_NUM_THREADS") int_of_string_opt with
  | Some n -> max 0 n
  | None -> max 1 (Domain.recommended_domain_count () - 1)

(** OxCaml allows 128 domains by default. This leaves some for tasks with a
    domain of their own. *)
let hard_worker_limit = 96

let no_tasks = { front = []; back = [] }

let scheduler =
  Atomic.make
    { queues = List.init (max_priority + 1) (fun _ -> no_tasks);
      queued = 0;
      workers = 0;
      idle = 0;
      blocked = 0;
      dedicated_running = 0;
      worker_limit = hard_worker_limit;
      shutting_down = false
    }

(** Replaces the state [s] of the scheduler by [fst (f s)], atomically, and
    returns [snd (f s)]. *)
let rec update f =
  let old = Atomic.get scheduler in
  let next, result = f old in
  if Atomic.compare_and_set scheduler old next then result else update f

let[@inline] running s = s.workers - s.idle - s.blocked

(** Whether the program has asked for tasks to run in parallel. Lean's programs
    call [lean_init_task_manager] when their modules have been initialised;
    until then, in Lean too, a task runs where it is created. That is what makes
    it sound to share the constants of the modules as they are initialised: no
    other domain exists yet. *)
let started = Atomic.make false

let init () = Atomic.set started true

(** Whether there is no pool: none was asked for, or the runtime cannot make
    domains (OxCaml must be configured with [--enable-multidomain] for that).
    Tasks then run where they are started, as soon as they can. *)
let[@inline] serial () =
  (not (Atomic.get started))
  || max_workers = 0
  || (Atomic.get scheduler).worker_limit = 0

let push queue cell = { queue with back = cell :: queue.back }

let pop queue =
  match queue.front, queue.back with
  | cell :: front, _ -> Some (cell, { queue with front })
  | [], [] -> None
  | [], (_ :: _ as back) -> (
    match List.rev back with
    | cell :: front -> Some (cell, { front; back = [] })
    | [] -> None)

let rec pop_first = function
  | [] -> None
  | queue :: queues -> (
    match pop queue with
    | Some (cell, queue) -> Some (cell, queue :: queues)
    | None ->
      Option.map
        (fun (cell, queues) -> cell, queue :: queues)
        (pop_first queues))

let enqueued s cell =
  let index = max 0 (max_priority - cell.priority) in
  { s with
    queues =
      List.mapi (fun i q -> if i = index then push q cell else q) s.queues;
    queued = s.queued + 1
  }

(* Sleeping. [pool_lock] and [work_available] are for workers with nothing to
   run; [done_lock] and [task_done] for whoever waits for a task to finish, or
   for the pool to become quiet. A state is always changed first, and those who
   might be waiting for the change are woken with the lock held; they look at
   the state with the lock held before they sleep. *)

let pool_lock = Mutex.create ()

let work_available = Condition.create ()

let done_lock = Mutex.create ()

let task_done = Condition.create ()

(** How many domains are, or are about to be, asleep on [task_done]. *)
let waiters = Atomic.make 0

let wake_worker () =
  Mutex.lock pool_lock;
  Condition.signal work_available;
  Mutex.unlock pool_lock

let wake_waiters () =
  if Atomic.get waiters > 0
  then (
    Mutex.lock done_lock;
    Condition.broadcast task_done;
    Mutex.unlock done_lock)

(** Sleeps until [finished ()]. *)
let sleep_until finished =
  Atomic.incr waiters;
  Mutex.lock done_lock;
  while not (finished ()) do
    Condition.wait task_done done_lock
  done;
  Mutex.unlock done_lock;
  Atomic.decr waiters

(* What each domain is doing *)

type context =
  { mutable current : cell option; [@atomic]  (** The task being run. *)
    mutable in_pool : bool [@atomic]  (** Whether the domain is a worker. *)
  }

let context_key =
  Domain.Safe.DLS.new_key (fun () -> { current = None; in_pool = false })

let[@inline] context () = Domain.Safe.DLS.get context_key

(* Lean closures *)

(** [f], a Lean closure, applied to [x]. *)
let[@inline] apply (f : value) (x : Obj.t) : Obj.t =
  (Obj.obj (Lean_share.get f) : Obj.t -> Obj.t) x

(** The same for a closure that returns an [IO] action, which is run. *)
let[@inline] apply_io (f : value) (x : Obj.t) : Obj.t =
  (Obj.obj (Lean_share.get f) : Obj.t -> unit -> Obj.t) x ()

(* Tasks *)

let new_cell stage ~priority =
  { mark = Lean_mark.task_shared;
    state = Pending { stage; dependents = [] };
    canceled = false;
    priority
  }

let pure (value : Obj.t) : cell =
  { mark = Lean_mark.task_local;
    state = Done (Lean_share.local value);
    canceled = false;
    priority = 0
  }

let[@inline] finished cell =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done _ | Failed _ -> true
  | Pending _ -> false

(** The value of a task that has finished. *)
let result cell =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done value -> Lean_share.get value
  | Failed exn -> raise (Obj.obj (Lean_share.get exn) : exn)
  | Pending _ -> failwith "Lean runtime: the task has not finished"

(** Whether a job can be run now. *)
let ready = function
  | Run _ -> true
  | Map { source; _ } | Bind { source; _ } | Forward source -> finished source

type outcome =
  | Value of Obj.t
  | Task of cell

let perform = function
  | Run f -> Value (apply f (Obj.repr ()))
  | Map { f; source; io = false } -> Value (apply f (result source))
  | Map { f; source; io = true } -> Value (apply_io f (result source))
  | Bind { f; source; io = false } -> Task (Obj.obj (apply f (result source)))
  | Bind { f; source; io = true } -> Task (Obj.obj (apply_io f (result source)))
  | Forward source -> Value (result source)

let report_failure exn =
  prerr_endline
    ("Lean runtime: a task raised an exception: " ^ Printexc.to_string exn)

(** Makes [cell] start: in the queue of its priority (waking or creating a
    worker for it), in a domain of its own, or here and now. *)
let rec start cell =
  if cell.priority = synchronous || serial ()
  then run cell
  else if cell.priority = dedicated
  then start_dedicated cell
  else enqueue cell

and enqueue (cell : cell) =
  let action =
    update (fun s ->
        if s.worker_limit = 0
        then s, `Run
        else
          let s = enqueued s cell in
          if s.idle >= s.queued
          then s, `Wake
          else if
            s.workers - s.blocked < max_workers && s.workers < s.worker_limit
          then { s with workers = s.workers + 1; idle = s.idle + 1 }, `Spawn
          else if s.idle > 0
          then s, `Wake
          else s, `Nothing)
  in
  match action with
  | `Run -> run cell
  | `Wake -> wake_worker ()
  | `Spawn -> spawn_worker ()
  | `Nothing -> ()

and spawn_worker () =
  match (Domain.Safe.spawn [@alert "-do_not_spawn_domains"]) worker with
  | (_ : unit Domain.t) -> ()
  | exception Failure _ ->
    (* There are no more domains to be had. If there are none at all, whatever
       is queued is run here. *)
    let workers =
      update (fun s ->
          let left = s.workers - 1 in
          let idle = s.idle - 1 in
          { s with workers = left; idle; worker_limit = left }, left)
    in
    if workers = 0 then run_queued ()

and start_dedicated (cell : cell) =
  update (fun s -> { s with dedicated_running = s.dedicated_running + 1 }, ());
  let finish () =
    let shutting_down =
      update (fun s ->
          ( { s with dedicated_running = s.dedicated_running - 1 },
            s.shutting_down ))
    in
    if shutting_down then wake_waiters ()
  in
  let body () =
    run cell;
    finish ()
  in
  match (Domain.Safe.spawn [@alert "-do_not_spawn_domains"]) body with
  | (_ : unit Domain.t) -> ()
  | exception Failure _ ->
    (* Without a domain for it, the task goes first in the pool. *)
    finish ();
    enqueue cell

and worker () =
  Atomic.Loc.set [%atomic.loc (context ()).in_pool] true;
  work ()

and work () =
  let cell =
    update (fun s ->
        if s.queued = 0 || running s >= max_workers
        then s, None
        else
          match pop_first s.queues with
          | None -> s, None
          | Some (cell, queues) ->
            ( { s with queues; queued = s.queued - 1; idle = s.idle - 1 },
              Some cell ))
  in
  (match cell with
  | Some cell ->
    run cell;
    let shutting_down =
      update (fun s -> { s with idle = s.idle + 1 }, s.shutting_down)
    in
    if shutting_down then wake_waiters ()
  | None ->
    Mutex.lock pool_lock;
    let s = Atomic.get scheduler in
    if s.queued = 0 || running s >= max_workers
    then Condition.wait work_available pool_lock;
    Mutex.unlock pool_lock);
  work ()

and run_queued () =
  let cell =
    update (fun s ->
        match pop_first s.queues with
        | None -> s, None
        | Some (cell, queues) ->
          { s with queues; queued = s.queued - 1 }, Some cell)
  in
  match cell with
  | None -> ()
  | Some cell ->
    run cell;
    run_queued ()

(** Runs [cell] if it can run and nothing else has started it. *)
and run (cell : cell) =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done _ | Failed _ | Pending { stage = Running | Promised; _ } -> ()
  | Pending { stage = Waiting job; dependents } as old ->
    if ready job
    then
      if
        Atomic.Loc.compare_and_set [%atomic.loc cell.state] old
          (Pending { stage = Running; dependents })
      then run_claimed cell job
      else run cell

and run_claimed (cell : cell) job =
  let context = context () in
  let outer = Atomic.Loc.exchange [%atomic.loc context.current] (Some cell) in
  let outcome =
    match perform job with
    | outcome -> Ok outcome
    | exception exn ->
      report_failure exn;
      Error exn
  in
  Atomic.Loc.set [%atomic.loc context.current] outer;
  match outcome with
  | Ok (Value value) -> finish cell (Done (Lean_share.share value))
  | Error exn -> finish cell (Failed (Lean_share.share (Obj.repr exn)))
  | Ok (Task next) -> forward cell next

(** [cell] is to finish as [next] does. *)
and forward (cell : cell) next =
  Lean_share.share_value (Obj.repr next);
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done _ | Failed _ -> ()
  | Pending { dependents; _ } as old ->
    if
      Atomic.Loc.compare_and_set [%atomic.loc cell.state] old
        (Pending { stage = Waiting (Forward next); dependents })
    then add_dependent next cell
    else forward cell next

(** Starts [cell] when [source] has finished. *)
and add_dependent (source : cell) (cell : cell) =
  match Atomic.Loc.get [%atomic.loc source.state] with
  | Done _ | Failed _ -> start cell
  | Pending { stage; dependents } as old ->
    if
      not
        (Atomic.Loc.compare_and_set [%atomic.loc source.state] old
           (Pending { stage; dependents = cell :: dependents }))
    then add_dependent source cell

(** Finishes [cell], unless it has finished already (as a promise that is
    resolved twice has), and starts the tasks that depend on it. *)
and finish (cell : cell) (final : state) =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done _ | Failed _ -> ()
  | Pending { dependents; _ } as old ->
    if Atomic.Loc.compare_and_set [%atomic.loc cell.state] old final
    then (
      wake_waiters ();
      let canceled = Atomic.Loc.get [%atomic.loc cell.canceled] in
      List.iter
        (fun dependent ->
          if canceled then Atomic.Loc.set [%atomic.loc dependent.canceled] true;
          start dependent)
        (List.rev dependents))
    else finish cell final

(* Waiting for tasks *)

(** A worker is about to sleep inside a task: the pool may run another task in
    its place, on a new worker if need be. *)
let worker_blocks () =
  let action =
    update (fun s ->
        let s = { s with blocked = s.blocked + 1 } in
        if s.queued = 0
        then s, `Nothing
        else if s.idle > 0
        then s, `Wake
        else if s.workers < s.worker_limit
        then { s with workers = s.workers + 1; idle = s.idle + 1 }, `Spawn
        else s, `Nothing)
  in
  (match action with
  | `Wake -> wake_worker ()
  | `Spawn -> spawn_worker ()
  | `Nothing -> ());
  if (Atomic.get scheduler).shutting_down then wake_waiters ()

let worker_resumes () = update (fun s -> { s with blocked = s.blocked - 1 }, ())

(** Whether nothing is running or about to run that could finish a task. *)
let quiet s = s.queued = 0 && running s = 0 && s.dedicated_running = 0

(** Sleeps until [finished ()]; some task has to finish for that. Without other
    domains nothing can: only the finaliser of a promise that has been dropped.
*)
let wait_until finished =
  let s = Atomic.get scheduler in
  if s.workers = 0 && s.dedicated_running = 0
  then (
    Gc.full_major ();
    if not (finished ())
    then failwith "Lean runtime: waiting for a task that nothing can finish")
  else
    let in_pool = Atomic.Loc.get [%atomic.loc (context ()).in_pool] in
    if in_pool then worker_blocks ();
    sleep_until finished;
    if in_pool then worker_resumes ()

(** Waits for [cell] to finish, running it here if nothing has started it. *)
let rec wait cell =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done _ | Failed _ -> ()
  | Pending { stage = Waiting job; _ } when ready job ->
    run cell;
    wait cell
  | Pending { stage = Promised; _ } ->
    (* A promise that is dropped is resolved by its finaliser. If nothing else
       is going on, that is all that there is to wait for. *)
    if quiet (Atomic.get scheduler) then Gc.full_major ();
    if not (finished cell) then wait_until (fun () -> finished cell)
  | Pending { stage = Waiting _ | Running; _ } ->
    wait_until (fun () -> finished cell)

let get (cell : 'a t) : 'a =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Done value -> Obj.obj (Lean_share.get value)
  | Failed _ | Pending _ ->
    wait cell;
    Obj.obj (result cell)

(** [task], which Lean code supplied, safe to use from the pool. *)
let shared (task : 'a t) : cell =
  Lean_share.share_value (Obj.repr task);
  task

let spawn_job job ~priority : cell =
  let cell = new_cell (Waiting job) ~priority in
  start cell;
  cell

let spawn (f : unit -> 'a) ~priority : 'a t =
  if serial ()
  then pure (Obj.repr (f ()))
  else spawn_job (Run (Lean_share.share (Obj.repr f))) ~priority

(** A task for [job], which uses the value of [source]. With [sync], it runs
    where [source] finishes. *)
let after (source : cell) job ~priority ~sync : cell =
  let priority = if sync then synchronous else priority in
  let cell = new_cell (Waiting job) ~priority in
  add_dependent source cell;
  cell

let[@inline] immediate source ~sync = (sync || serial ()) && finished source

let map_job f source ~io ~priority ~sync =
  let source = shared source in
  after source (Map { f = Lean_share.share f; source; io }) ~priority ~sync

let bind_job f source ~io ~priority ~sync =
  let source = shared source in
  after source (Bind { f = Lean_share.share f; source; io }) ~priority ~sync

let map (f : 'a -> 'b) (source : 'a t) ~priority ~sync : 'b t =
  if immediate source ~sync
  then pure (Obj.repr (f (get source)))
  else map_job (Obj.repr f) source ~io:false ~priority ~sync

let bind (source : 'a t) (f : 'a -> 'b t) ~priority ~sync : 'b t =
  if immediate source ~sync
  then f (get source)
  else bind_job (Obj.repr f) source ~io:false ~priority ~sync

(** The same for functions that return [BaseIO] actions. *)
let map_io (f : 'a -> unit -> 'b) (source : 'a t) ~priority ~sync : 'b t =
  if immediate source ~sync
  then pure (Obj.repr (f (get source) ()))
  else map_job (Obj.repr f) source ~io:true ~priority ~sync

let bind_io (source : 'a t) (f : 'a -> unit -> 'b t) ~priority ~sync : 'b t =
  if immediate source ~sync
  then f (get source) ()
  else bind_job (Obj.repr f) source ~io:true ~priority ~sync

(** The value of the first of [tasks] that has finished, waiting for one if need
    be. *)
let wait_any (tasks : 'a t list) : 'a =
  let first () = List.find_opt finished tasks in
  if Option.is_none (first ())
  then wait_until (fun () -> Option.is_some (first ()));
  match first () with
  | Some cell -> Obj.obj (result cell)
  | None -> failwith "Lean runtime: IO.waitAny of no tasks"

let cancel (cell : 'a t) =
  if not (finished cell) then Atomic.Loc.set [%atomic.loc cell.canceled] true

(** Whether the task being run has been cancelled. *)
let check_canceled () =
  match Atomic.Loc.get [%atomic.loc (context ()).current] with
  | None -> false
  | Some cell ->
    Atomic.Loc.get [%atomic.loc cell.canceled]
    || (Atomic.get scheduler).shutting_down

(** [IO.TaskState]: waiting, running or finished. *)
let state (cell : 'a t) =
  match Atomic.Loc.get [%atomic.loc cell.state] with
  | Pending { stage = Waiting _; _ } -> 0
  | Pending { stage = Running | Promised; _ } -> 1
  | Done _ | Failed _ -> 2

(* Promises. Lean resolves a promise that is dropped to [none] when its
   reference count reaches zero. Here that happens when the collector finds that
   the promise is unreachable, which is later, and (for a program that does
   nothing but wait for it) possibly never. *)

type 'a promise = { task : cell }

let resolve_option (promise : 'a promise) (value : 'a option) =
  finish promise.task (Done (Lean_share.share (Obj.repr value)))

let new_promise () : 'a promise =
  let promise = { task = new_cell Promised ~priority:0 } in
  Gc.finalise (fun promise -> resolve_option promise None) promise;
  promise

let resolve (promise : 'a promise) (value : 'a) =
  resolve_option promise (Some value)

let promise_result (promise : 'a promise) : 'a option t = promise.task

(* The end of the program. Lean's [lean_finalize_task_manager] lets the workers
   finish everything that is queued or running, tasks that nothing waits for
   included, while [IO.checkCanceled] is true. A worker that sleeps for
   something that can no longer happen is abandoned (Lean would not exit).
   [IO.Process.exit] does not wait, as in Lean. *)

let exiting = Atomic.make false

(** To be called before [exit] where Lean calls C's [exit]. *)
let exit_without_waiting () = Atomic.set exiting true

let finalize () =
  let s = Atomic.get scheduler in
  let started = s.workers > 0 || s.dedicated_running > 0 || s.queued > 0 in
  let in_task =
    Option.is_some (Atomic.Loc.get [%atomic.loc (context ()).current])
  in
  if started && (not in_task) && not (Atomic.get exiting)
  then (
    update (fun s -> { s with shutting_down = true }, ());
    run_queued ();
    sleep_until (fun () -> quiet (Atomic.get scheduler)))

let () = Domain.Safe.at_exit finalize
