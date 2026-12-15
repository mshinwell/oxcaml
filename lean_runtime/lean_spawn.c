/******************************************************************************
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
 ******************************************************************************/


/* Starts a child process.

   This is in C because OxCaml's [Unix.fork] refuses to work once a domain
   has been created, as the child could not go on running OxCaml code, and
   Lean's tasks run on domains. [Unix.create_process] cannot change the
   working directory or the session of the child, restore its handling of
   [SIGPIPE], or tell why the command could not be run. The child here only
   makes system calls between [fork] and [exec]. */

#define CAML_NAME_SPACE
#include <caml/mlvalues.h>
#include <caml/memory.h>

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/wait.h>

extern char **environ;

static char **strings_of_array(value array)
{
  mlsize_t n = Wosize_val(array);
  char **strings = caml_stat_alloc((n + 1) * sizeof(char *));
  for (mlsize_t i = 0; i < n; i++)
    strings[i] = caml_stat_strdup(String_val(Field(array, i)));
  strings[n] = NULL;
  return strings;
}

static void free_strings(char **strings)
{
  if (strings == NULL) return;
  for (char **s = strings; *s != NULL; s++) caml_stat_free(*s);
  caml_stat_free(strings);
}

static void child(const char *cmd, char **argv, char **env, const char *cwd,
                  const int *fds, int new_session, int report)
{
  int error;
  for (int i = 0; i < 3; i++)
    if (fds[i] != i && dup2(fds[i], i) < 0) goto failed;
  if (cwd != NULL && chdir(cwd) < 0) goto failed;
  if (new_session) setsid();
  signal(SIGPIPE, SIG_DFL);
  if (env != NULL) environ = env;
  execvp(cmd, argv);
failed:
  error = errno;
  if (write(report, &error, sizeof(error)) < 0) _exit(127);
  _exit(127);
}

/* [fds] are the standard input, output and error of the child. Returns the
   process identifier, or the negation of [errno] if the child could not be
   created or could not run the command. */
CAMLprim value lean_spawn_process(value v_cmd, value v_argv, value v_env,
                                  value v_cwd, value v_fds,
                                  value v_new_session)
{
  char *cmd = caml_stat_strdup(String_val(v_cmd));
  char **argv = strings_of_array(v_argv);
  char **env =
    Is_block(v_env) ? strings_of_array(Field(v_env, 0)) : NULL;
  char *cwd =
    Is_block(v_cwd) ? caml_stat_strdup(String_val(Field(v_cwd, 0))) : NULL;
  int fds[3];
  int report[2];
  int error = 0;
  pid_t pid = -1;
  for (int i = 0; i < 3; i++) fds[i] = Int_val(Field(v_fds, i));
  if (pipe(report) < 0) {
    error = errno;
  } else {
    fcntl(report[0], F_SETFD, FD_CLOEXEC);
    fcntl(report[1], F_SETFD, FD_CLOEXEC);
    pid = fork();
    if (pid == 0)
      child(cmd, argv, env, cwd, fds, Bool_val(v_new_session), report[1]);
    if (pid < 0) error = errno;
    close(report[1]);
    if (pid > 0) {
      ssize_t n;
      do {
        n = read(report[0], &error, sizeof(error));
      } while (n < 0 && errno == EINTR);
      if (n != (ssize_t)sizeof(error)) error = 0;
      if (error != 0) {
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) { }
      }
    }
    close(report[0]);
  }
  caml_stat_free(cmd);
  free_strings(argv);
  free_strings(env);
  if (cwd != NULL) caml_stat_free(cwd);
  return Val_long(error != 0 ? -(long)error : (long)pid);
}

CAMLprim value lean_spawn_process_bytecode(value *argv, int argn)
{
  (void)argn;
  return lean_spawn_process(argv[0], argv[1], argv[2], argv[3], argv[4],
                            argv[5]);
}
