#!/bin/bash
#******************************************************************************
#*                                  OxCaml                                    *
#* -------------------------------------------------------------------------- *
#*                               MIT License                                  *
#*                                                                            *
#* Copyright (c) 2026 Jane Street Group LLC                                   *
#* opensource-contacts@janestreet.com                                         *
#*                                                                            *
#* Permission is hereby granted, free of charge, to any person obtaining a    *
#* copy of this software and associated documentation files (the "Software"), *
#* to deal in the Software without restriction, including without limitation  *
#* the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
#* and/or sell copies of the Software, and to permit persons to whom the      *
#* Software is furnished to do so, subject to the following conditions:       *
#*                                                                            *
#* The above copyright notice and this permission notice shall be included    *
#* in all copies or substantial portions of the Software.                     *
#*                                                                            *
#* THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
#* IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
#* FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
#* THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
#* LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
#* FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
#* DEALINGS IN THE SOFTWARE.                                                  *
#******************************************************************************


# against_model.sh MODEL BUILD : what `make against-model MODEL=ROOT` runs. It
# compiles the files of against_model/ (against_model/README.md), which say of
# ported functions what a Spec file of the model says must hold. It prints
# the theorems selected from FooProofs.v by step 5, with their statements
# and what they rest on. It follows no file of the compiler.
#
# MODEL is the root of a tree of this repository in which `make -C rocq all`
# has run: the model's compiled files are read there, beside its .v files.
# Nothing is written there, and nothing of the model is compiled. MODEL may
# be a name from the port's folder (../model): the script makes ONE ABSOLUTE
# NAME of it before it reads anything, and the model's list of flags, the
# commit that is printed and the directories that Rocq is given are all of
# that name. BUILD is the port's directory of builds (_build): the port's
# real build is read in BUILD/real (the Makefile makes it first), and
# everything that this script writes is under BUILD/against_model, which it
# makes anew. ROCQ in the environment names another program than rocq.
# AGAINST_MODEL_JOBS in the environment, a number above 1, has step 4
# compile that many files at a time, and step 5 run Rocq on that many
# check files at a time (steps 4 and 5, below); without it, or at 1,
# the script runs Rocq on one file after the other, as it always did.
#
# WHAT IT DOES, in this order:
#  0. It makes MODEL absolute (cd, then pwd -P). It stops if MODEL is not a
#     directory, if the model's list of flags is not in it, or if git says
#     that the root of MODEL's tree is another directory (the commit of
#     step 2 would be of that other tree).
#  1. It reads the flags of the model from the model's own list,
#     MODEL/middle_end/flambda2/rocq/_CoqProject (the model's make stops if
#     that list is not the flags that it gives to Rocq): each line `-Q DIR
#     NAME`, with DIR taken from that folder. A line that is neither blank,
#     nor a comment, nor of that form stops the script.
#  2. It prints MODEL as it made it, the commit of the model's tree and of
#     the port's tree, and for each how many files have a change that is
#     not committed (in the port: of the port's folder). IT DOES NOT STOP
#     AT A CHANGE: a record of a run says these lines. IT DOES NOT KNOW
#     whether the model's compiled files are of the model's .v files.
#  3. It refuses a file of against_model/ with a sentence that begins
#     `Axiom`, `Parameter`, `Conjecture` or `Admitted` (or their plurals),
#     or with the word `admit`. (It reads lines, and does not know a
#     comment: write none that begins so.) THIS IS A RULE OF LINES AND
#     WORDS. It does not show that a file takes nothing without a proof:
#     the reader of the files does, with the list of step 5.
#  4. It copies the .v files of against_model/ to BUILD/against_model and
#     Rocq compiles them there, in the order of their dependencies, with the
#     model's flags, the port's real build as the library SimplifyPort, and
#     that directory as the library SimplifyPortAgainstModel.
#     WITH AGAINST_MODEL_JOBS=N, N ABOVE 1, N FILES ARE COMPILED AT A TIME,
#     each only after every file that it requires: [rocq dep] writes, for
#     each file, a rule of make (its compiled file after the compiled
#     files that it requires), and make runs the rules, N at a time. ONLY
#     THE FILES OF BUILD/against_model ARE IN WHAT MAKE READS: of each rule
#     the script keeps the names without a directory, the rule that makes
#     a compiled file is for the .v files of that directory by name, and
#     the script of one compile refuses a name with a directory. So make
#     has no rule for a compiled file of the model or of the port's real
#     build, and does not look at one, whatever its time. The
#     command for a file is the same; the order of the files is not the
#     order of one process, and what the compiles print may be mixed.
#     Step 5 says below what N changes in it: the text of the theorems
#     is to be the same text. make starts
#     no compile after one has failed (those that run are left to end);
#     the script names the file that Rocq did not compile and ends with
#     the status 1. make reads a name with white space as two names: the
#     script refuses such a name (MODEL, BUILD, ROCQ) with the status 2.
#  5. For each file FooProofs.v, each line that begins `Theorem` must be
#     `Theorem NAME : STATEMENT.`, where STATEMENT is a name that
#     FooSpec.v defines. For each, the script writes sentences of Rocq in
#     a file FooTheorems.v, and Rocq compiles that file. EVERY NAME IN
#     THEM IS WRITTEN WHOLE, from the library:
#     SimplifyPortAgainstModel.FooProofs.NAME,
#     SimplifyPortAgainstModel.FooSpec.STATEMENT. AND FooTheorems.v
#     IMPORTS NO FILE OF THE FOLDER: it requires them. So no name that a
#     file of the folder defines, and no name that it gives to a module,
#     can stand there in the place of another: a Proofs file that has a
#     module of the name FooSpec, or that defines the statement's name
#     again, does not change what the sentences name. AND ROCQ WRITES
#     EVERY NAME OF WHAT IT PRINTS IN FULL (its flag Printing Fully
#     Qualified, which FooTheorems.v sets): with its library, its file
#     and its modules, a name of this folder, of the port, of the model
#     and of Rocq's own library alike. Without the flag Rocq writes a
#     name with the fewest words that tell it from the other names that
#     are loaded, and every Spec file of the folder was loaded here
#     then: so the text of a theorem changed when a new file of the
#     folder loaded a file that the older ones did not. With the flag
#     the text of a theorem is not to depend on which other files are
#     loaded (against_model/README.md says what was tried). WHAT IS
#     LOADED NOW: for each Proofs file, FooTheorems.v requires the
#     local Spec files named by [rocq dep -sort], and that Proofs file.
#     The proposition definitions selected for unfolding are those of
#     the listed Spec files. FooTheorems.v has Rocq write its loaded
#     libraries to FooTheorems.libraries.out (Print Libraries, by
#     Redirect).
#     AFTER THE CHECK FILE COMPILES, the script reads recognized Spec
#     names from that list. It ends with status 2 if the own FooSpec
#     name is absent, or a recognized Spec name was not required.
#     Earlier command failures can stop it before this comparison.
#     The parser expects the current one-name-per-line format in the
#     SimplifyPortAgainstModel namespace; other lines are ignored.
#     The own-name check is not validation of every line or format.
#     The comparison does not test whether every required Spec was
#     needed, or prove text stability for arbitrary extra imports.
#     A name is written
#     as the file that it comes from has it: where that file reaches an
#     entry through a short name that it gives to a module
#     (`Module X := Y.`), the name is written through that short name,
#     SimplifyPortAgainstModel.FooSpec.X.NAME. AND ROCQ'S PRINTER CUTS
#     NOTHING. The printer writes three dots in the place of what is
#     nested deeper than its flag Printing Depth allows (50, if nothing
#     sets the flag: at 50 the last two statements of
#     FlambdaPortIntArithExactlyResultSpec.v have places cut).
#     FooTheorems.v sets the flag to 100000. AND THE SCRIPT STOPS, with
#     the status 2, if a line of what Rocq printed for a Proofs file has
#     three dots one after the other: so that every statement is
#     printed whole is the result of a command, and not of a reading.
#     IT GOES ON ONLY IF grep, asked to count those lines, ends with
#     the status 1 AND writes the count 0. What grep writes there goes
#     to no file, so the status that the script reads is grep's own;
#     and the count is a second witness that grep ran. (The script
#     does not know why three dots are there: those that a statement
#     has of its own, in a string, stop it too.) The sentences:
#     - Rocq CHECKS that the theorem of the Proofs file proves the
#       statement of the Spec file (a goal of the statement, closed by
#       the theorem). This prints nothing; if it fails, the script stops.
#     - the theorem with its statement's name (Check);
#     - THE WHOLE STATEMENT, with every definition of a proposition of
#       the Spec files of this folder unfolded (a definition whose type
#       is written Prop before its `:=`), so that the contracts stand in
#       it as the premises that they are. For this a Spec file has no
#       module of its own (`Module X.` .. `End X.`): the script stops at
#       one. A short name for a module (`Module X := Y.`) is none;
#     - what the theorem rests on (Print Assumptions). The contracts are
#       premises: Print Assumptions does not list them. It lists
#       parameters. THE SCRIPT DOES NOT JUDGE THAT LIST: the reader sees
#       whether each name is a parameter of the port or of its kit.
#     The same text is kept in BUILD/against_model/THEOREMS.txt.
#     WITH AGAINST_MODEL_JOBS=N, N ABOVE 1, the script first writes the
#     check file of every Proofs file (a file that it refuses stops it
#     there, before a theorem is printed). Then make runs Rocq on the
#     check files, N at a time: no check file requires another, and
#     what Rocq prints for FooTheorems.v goes to FooTheorems.out. Then
#     the script reads those files in the order of the names, and does
#     for each what it does at 1: what Rocq loaded, the three dots, the
#     print. So the text that is printed and THEOREMS.txt are to be
#     those of one file after the other. A CHECK FILE THAT ROCQ
#     REFUSES: make starts no other after it; the script names it and
#     ends with the status 1, AND NO THEOREM IS PRINTED (at 1 the
#     theorems of the files before it are printed first, and the
#     status is Rocq's).
#
# THE STATUSES THAT DECIDE. The script ends with 0 at its last line only.
# It ends with 1 when it refuses the files of against_model/; with 2 when
# it could not do its work (an argument, a tree, a grep that failed, a
# statement that Rocq's printer cut, a recognized name of a Spec file that
# Rocq loaded and that was not required, or the own Spec name absent from
# what Rocq loaded); with the status of a command of its own that failed,
# Rocq among them.
#  - grep, in four places: the lines that take something without a proof
#    (step 3), the lines that begin `Theorem` (step 5), the definition of a
#    statement in the Spec file (step 5), the lines of what Rocq printed
#    that have three dots (step 5). grep ends with 0 when a line has the
#    pattern, with 1 when no line has it, and with another status when it
#    failed. The script reads the status each time. At 0, step 3 refuses
#    the files; in step 5 the first two go on, and the last stops the
#    script (a statement is cut). At 1, step 3 goes on; in step 5 the
#    first two refuse the files (a Proofs file without a theorem; a
#    statement that the Spec file does not define), and the last goes on
#    if grep also wrote the count 0, and stops the script if it did not.
#    AT ANY OTHER STATUS THE SCRIPT STOPS, whatever grep printed before
#    it failed.
#    ONE OF THE FOUR SENDS WHAT GREP WRITES TO A FILE: the lines that
#    begin `Theorem`. If the shell cannot make that file it gives the
#    status 1 and does not run grep: the script then refuses the files,
#    with the words of a Proofs file without a theorem. The three others
#    send what grep writes to no file, and their status is grep's own.
#  - Every other command of which a failure would change an answer is a
#    command that stands alone, or one that gives a variable its text
#    ($(..)), and `set -e` ends the script when it fails: cd, git, ls, cp,
#    Rocq, awk, sed. Two of them fail ON PURPOSE in step 5: awk ends with 3
#    at a module of a Spec file; Rocq ends with an error at the file of
#    the theorems when a theorem does not prove the statement of the Spec
#    file.
#  - With AGAINST_MODEL_JOBS above 1, Rocq compiles the files of step 4
#    under make, where `set -e` does not see it. The script of one
#    compile reads Rocq's status, names the file if it is not 0, and
#    gives it to make; the script reads the status of make, and ends
#    with 1 if it is not 0. The check files of step 5 are run under
#    make in the same way, after every check file is written; what
#    Rocq printed for each is read and printed afterwards, in the
#    order of the names, so the text is that of AGAINST_MODEL_JOBS at 1.
#  - Two places are pipes, and the shell reads the last command of a pipe
#    only. The counts of step 2 (wc after printf, in the text of an echo):
#    a count that fails leaves its place empty on the printed line, and
#    decides nothing. The two names of a theorem's line (sed after
#    printf): a name that is empty stops the script, as a line that has
#    not the form does.
set -eu
if [ $# != 2 ] || [ -z "$1" ]; then
  echo "against-model: say where the built model is: make against-model MODEL=ROOT" >&2
  echo "  (ROOT: a tree of this repository in which make -C rocq all has run)" >&2
  exit 2
fi
B=$2
ROCQ=${ROCQ:-rocq}
jobs=${AGAINST_MODEL_JOBS:-1}
case "$jobs" in
'' | 0* | *[!0-9]*)
  echo "against-model: AGAINST_MODEL_JOBS is not a number from 1 up: $jobs" >&2
  exit 2
  ;;
esac

# 0. MODEL, as one absolute name. Every later line reads the model by it:
# the script changes its directory in step 4, and a name from the port's
# folder would be another place there.
if [ ! -d "$1" ]; then
  echo "against-model: MODEL is not a directory: $1" >&2
  exit 2
fi
model=$(CDPATH= cd -- "$1" && pwd -P)
model_rocq=$model/middle_end/flambda2/rocq
project=$model_rocq/_CoqProject
if [ ! -f "$project" ]; then
  echo "against-model: $project is not there: MODEL is not the root of a tree of this repository" >&2
  exit 2
fi
model_top=$(git -C "$model" rev-parse --show-toplevel)
model_top=$(CDPATH= cd -- "$model_top" && pwd -P)
if [ "$model_top" != "$model" ]; then
  echo "against-model: MODEL is $model, and git says that the root of its tree is $model_top: the commit that would be printed is not MODEL's" >&2
  exit 2
fi
if [ ! -f "$B/real/Kit_laws.vo" ]; then
  echo "against-model: the port's real build is not in $B/real: make real" >&2
  exit 2
fi

# 1. The flags of the model. (A last line without a newline at its end is
# read too.)
flags=()
while IFS= read -r line || [ -n "$line" ]; do
  case "$line" in
  ''|'#'*) ;;
  '-Q '*)
    set -- $line
    if [ $# != 3 ]; then
      echo "against-model: a line of $project that is not -Q DIR NAME: $line" >&2
      exit 2
    fi
    flags+=(-Q "$model_rocq/$2" "$3")
    ;;
  *)
    echo "against-model: a line of $project that is not -Q DIR NAME: $line" >&2
    exit 2
    ;;
  esac
done < "$project"

# 2. The two inputs. (Each command of git stands alone: in a pipe, one
# that fails would be a tree without a change.)
lines_of() {
  if [ -z "$1" ]; then echo 0; else printf '%s\n' "$1" | wc -l; fi
}
model_commit=$(git -C "$model" rev-parse HEAD)
model_status=$(git -C "$model" status --porcelain)
port_commit=$(git rev-parse HEAD)
port_status=$(git status --porcelain .)
echo "against-model: the model: $model"
echo "against-model: the model: commit $model_commit; files with a change that is not committed: $(lines_of "$model_status")"
echo "against-model: the port: commit $port_commit; files of the port's folder with a change that is not committed: $(lines_of "$port_status")"

# 3. Nothing is taken without a proof. grep's status is read: 0, a line
# was found; 1, none; any other, grep failed and nothing is known.
sources=$(ls against_model/*.v)
status=0
grep -n -E '^[[:space:]]*(Axioms?|Parameters?|Conjectures?|Admitted)([[:space:].]|$)|(^|[^A-Za-z0-9_])admit([^A-Za-z0-9_]|$)' $sources || status=$?
case $status in
0)
  echo "against-model: the lines above take something without a proof" >&2
  exit 1
  ;;
1) ;;
*)
  echo "against-model: grep failed (status $status) on the files of against_model/: it is not known whether one takes something without a proof" >&2
  exit 2
  ;;
esac

# 4. The files, compiled.
out=$B/against_model
rm -rf "$out"
mkdir -p "$out"
cp $sources "$out"/
cd "$out"
libraries=("${flags[@]}" -Q ../real SimplifyPort -Q . SimplifyPortAgainstModel)
if [ "$jobs" = 1 ]; then
  sorted=$("$ROCQ" dep -sort "${libraries[@]}" *.v)
  for v in $sorted; do
    # [rocq dep -sort] names the .v files in an order in which each comes
    # after what it requires, those of the libraries too, with their
    # directories. Only the files of this directory are compiled.
    v=${v#./}
    case "$v" in */*) continue ;; esac
    [ -f "$v" ] || continue
    echo "$ROCQ compile -q (the model's flags) -Q ../real SimplifyPort -Q . SimplifyPortAgainstModel $v"
    "$ROCQ" compile -q "${libraries[@]}" "$v"
  done
else
  # $jobs files at a time, each only after every file that it requires.
  # make reads the rules and the names: a name with white space would be
  # two names there.
  case "$model$PWD$ROCQ" in
  *[[:space:]]*)
    echo "against-model: AGAINST_MODEL_JOBS is $jobs, and MODEL, BUILD or ROCQ has white space in its name: make would read it as two names" >&2
    exit 2
    ;;
  esac
  echo "against-model: AGAINST_MODEL_JOBS is $jobs: the files are compiled $jobs at a time, each after every file that it requires"
  # The rules. [rocq dep] writes for each file one line of make: its
  # compiled file (and three other names), a colon, the file itself and
  # the compiled files that it requires, those of the libraries too, with
  # their directories. OF EACH LINE ONLY THE NAMES WITHOUT A DIRECTORY ARE
  # KEPT: the compiled file of a file of this directory, after the file
  # and after the compiled files of this directory that it requires. A
  # compiled file of the model, or of the port's real build, is in no
  # rule: make does not look at it, and cannot make it.
  "$ROCQ" dep "${libraries[@]}" *.v > rules-all.tmp
  awk '
    {
      colon = 0
      for (i = 1; i <= NF; i++) if ($i ~ /:$/) { colon = i; break }
      if (colon == 0) next
      target = $1; sub(/^\.\//, "", target)
      if (target !~ /^[A-Za-z0-9_]+\.vo$/) next
      line = target ":"
      for (i = colon + 1; i <= NF; i++) {
        f = $i; sub(/^\.\//, "", f)
        if (f ~ /^[A-Za-z0-9_]+\.vo?$/) line = line " " f
      }
      print line
    }' rules-all.tmp > rules.tmp
  # One rule for each .v file of this directory, and no other.
  for v in *.v; do
    status=0
    grep -q -E "^${v%.v}\.vo: $v( |\$)" rules.tmp || status=$?
    if [ "$status" != 0 ]; then
      echo "against-model: no rule for ${v%.v}.vo in what [rocq dep] wrote (grep: status $status)" >&2
      exit 2
    fi
  done
  if [ "$(wc -l < rules.tmp)" != "$(ls *.v | wc -l)" ]; then
    echo "against-model: the rules are not one for each .v file of the directory" >&2
    exit 2
  fi
  # The command for one file, in a script of its own: the line that the
  # loop above prints, then the command of the loop above, each name
  # written as the shell has it here. It reads Rocq's status, names the
  # file if Rocq failed, and ends with that status.
  {
    echo 'set -eu'
    echo 'case "$1" in'
    echo '*/* | *[!A-Za-z0-9_.]*)'
    echo '  echo "against-model: not a file of this directory, and not compiled: $1" >&2'
    echo '  exit 2'
    echo '  ;;'
    echo 'esac'
    printf 'echo %q "$1"\n' "$ROCQ compile -q (the model's flags) -Q ../real SimplifyPort -Q . SimplifyPortAgainstModel"
    echo 'status=0'
    printf '%q ' "$ROCQ" compile -q "${libraries[@]}"
    echo '"$1" || status=$?'
    echo 'if [ "$status" != 0 ]; then'
    echo '  echo "against-model: Rocq did not compile $1 (status $status)" >&2'
    echo 'fi'
    echo 'exit "$status"'
  } > compile-one.tmp
  # The file for make: no rule of make's own; the compiled files of the
  # .v files of this directory, by name; how one OF THEM is made (the
  # rule is for these names and for no other file); the rules above.
  {
    echo '.SUFFIXES:'
    echo 'OURS := $(patsubst %.v,%.vo,$(wildcard *.v))'
    echo 'all: $(OURS)'
    echo '$(OURS): %.vo: %.v'
    printf '\t@bash compile-one.tmp $<\n'
    echo 'include rules.tmp'
  } > rules.mk.tmp
  # make, with nothing of a make that may have started this script (its
  # flags, its count of jobs) and nothing that the environment gives
  # every make: GNUMAKEFLAGS (flags, as -k, with which make goes on after
  # a compile has failed) and MAKEFILES (files that make would read before
  # this one). Its status is read: `set -e` does not see a compile under
  # it.
  status=0
  env -u MAKEFLAGS -u MFLAGS -u MAKELEVEL -u GNUMAKEFLAGS -u MAKEFILES make -r -f rules.mk.tmp -j "$jobs" all || status=$?
  if [ "$status" != 0 ]; then
    echo "against-model: make ended with the status $status: a file of against_model/ was not compiled (a line above, 'Rocq did not compile', names it, under Rocq's error)" >&2
    exit 1
  fi
  rm -f rules-all.tmp rules.tmp compile-one.tmp rules.mk.tmp
fi
for v in *.v; do
  if [ ! -f "${v%.v}.vo" ]; then
    echo "against-model: $v was not compiled" >&2
    exit 1
  fi
done

# 5. The theorems.
specs=$(ls *Spec.v)
# The definitions of propositions: from `Definition NAME` to the first
# `:=`, the text ends `: Prop :=`. Each is written whole,
# SimplifyPortAgainstModel.FooSpec.NAME. That is its name only if no
# module of the file is around it: awk ends with the status 3 at a line
# `Module X` without `:=`, and `set -e` ends the script.
awk '
  FNR == 1 { file = FILENAME; sub(/\.v$/, "", file) }
  /^[[:space:]]*Module[[:space:]]/ && !index($0, ":=") {
    printf "against-model: %s, line %d: a Spec file has no module of its own\n", FILENAME, FNR > "/dev/stderr"
    exit 3
  }
  /^[[:space:]]*Definition[[:space:]]/ { name = $2; head = ""; collecting = 1 }
  collecting {
    head = head " " $0
    if (index($0, ":=")) {
      collecting = 0
      if (head ~ /: Prop :=/) print "SimplifyPortAgainstModel." file "." name
    }
  }' $specs > propositions.tmp
# THE WORK ON ONE Proofs FILE, IN THREE PARTS, each a function that the
# script calls as a command (not inside `$( )` and not before `||`: so
# `set -e` holds in it, and an `exit` in it ends the script). The parts
# leave each other files with the name of the Proofs file:
# FooTheorems.v, FooTheorems.lines.tmp, FooTheorems.specs.tmp,
# FooTheorems.out, FooTheorems.libraries.out.
#
# write_check FooProofs.v : the check file FooTheorems.v.
write_check() {
  proofs=$1
  name=${proofs%Proofs.v}
  if [ ! -f "${name}Spec.v" ]; then
    echo "against-model: $proofs has no ${name}Spec.v" >&2
    exit 1
  fi
  # Select the local Spec files named by [rocq dep -sort] for this
  # Proofs file, as in step 4. Below, after the check file compiles,
  # compare the recognized loaded Spec names with this selection.
  # This does not test whether every selected file was needed.
  needed=$("$ROCQ" dep -sort "${libraries[@]}" "$proofs")
  spec_modules=
  for v in $needed; do
    v=${v#./}
    case "$v" in
    */*) continue ;;
    *Spec.v) ;;
    *) continue ;;
    esac
    [ -f "$v" ] || continue
    spec_modules="$spec_modules ${v%.v}"
  done
  # Their definitions of propositions, of the list made above.
  definitions=$(awk -v modules="$spec_modules" '
    BEGIN {
      n = split(modules, module, " ")
      for (i = 1; i <= n; i++) needed["SimplifyPortAgainstModel." module[i]] = 1
    }
    { file = $0; sub(/\.[^.]*$/, "", file); if (file in needed) printf "%s ", $0 }
    ' propositions.tmp)
  check=${name}Theorems.v
  {
    # The Spec files selected above are required, for the definitions
    # that are unfolded, and this Proofs file. NOTHING OF THE
    # FOLDER IS IMPORTED: each name below is whole, and no name of a file
    # of the folder is in the way of it.
    echo "From SimplifyPortAgainstModel Require$spec_modules ${name}Proofs."
    echo "Set Printing Width 78."
    # Every name of what is printed, in full: the head says why.
    echo "Set Printing Fully Qualified."
    # Nothing of what is printed is cut: the head says why.
    echo "Set Printing Depth 100000."
    # What Rocq has loaded goes to the file FooTheorems.libraries.out, and
    # not to the
    # text: it is read below.
    echo "Redirect \"${name}Theorems.libraries\" Print Libraries."
  } > "$check"
  # The lines that begin Theorem. grep's status is read: 0, the list is
  # whole; 1, the file has no theorem; any other, grep failed, and what it
  # wrote before is not the list.
  status=0
  grep -E '^[[:space:]]*Theorem([[:space:]]|$)' "$proofs" > "${name}Theorems.lines.tmp" || status=$?
  case $status in
  0) ;;
  1)
    echo "against-model: $proofs has no theorem" >&2
    exit 1
    ;;
  *)
    echo "against-model: grep failed (status $status) on $proofs: its theorems are not known" >&2
    exit 2
    ;;
  esac
  while IFS= read -r line; do
    theorem=$(printf '%s\n' "$line" | sed -n -E 's/^Theorem ([A-Za-z_][A-Za-z0-9_'"'"']*) : ([A-Za-z_][A-Za-z0-9_'"'"']*)\.$/\1/p')
    statement=$(printf '%s\n' "$line" | sed -n -E 's/^Theorem ([A-Za-z_][A-Za-z0-9_'"'"']*) : ([A-Za-z_][A-Za-z0-9_'"'"']*)\.$/\2/p')
    if [ -z "$theorem" ] || [ -z "$statement" ]; then
      echo "against-model: $proofs: a theorem is one line, Theorem NAME : STATEMENT. ; this is not: $line" >&2
      exit 1
    fi
    # The statement is a definition of the Spec file. grep's status is
    # read: 0, it is; 1, it is not; any other, grep failed.
    status=0
    grep -q -E "^Definition $statement([[:space:]]|$)" "${name}Spec.v" || status=$?
    case $status in
    0) ;;
    1)
      echo "against-model: $proofs: the statement $statement of the theorem $theorem is not a definition of ${name}Spec.v" >&2
      exit 1
      ;;
    *)
      echo "against-model: grep failed (status $status) on ${name}Spec.v: it is not known whether it defines $statement" >&2
      exit 2
      ;;
    esac
    whole_statement=SimplifyPortAgainstModel.${name}Spec.$statement
    whole_theorem=SimplifyPortAgainstModel.${name}Proofs.$theorem
    {
      echo "Goal $whole_statement. Proof. exact $whole_theorem. Qed."
      echo "Check $whole_theorem."
      echo "Eval cbv beta delta [$definitions] in $whole_statement."
      echo "Print Assumptions $whole_theorem."
    } >> "$check"
  done < "${name}Theorems.lines.tmp"
  rm -f "${name}Theorems.lines.tmp"
  # The Spec files that were required, for read_check.
  printf '%s\n' "$spec_modules" > "${name}Theorems.specs.tmp"
}
# run_check FooProofs.v : Rocq on the check file; what it prints, under
# one line that names the Proofs file, goes to FooTheorems.out.
run_check() {
  proofs=$1
  name=${proofs%Proofs.v}
  check=${name}Theorems.v
  {
    echo "==== the theorems of $proofs: each with its statement's name, then its whole statement, then what it rests on ===="
    "$ROCQ" compile -q -output-directory . "${libraries[@]}" "$check"
  } > "${name}Theorems.out"
}
# read_check FooProofs.v : what Rocq loaded and whether a statement is
# cut; then the text is printed and kept.
read_check() {
  proofs=$1
  name=${proofs%Proofs.v}
  spec_modules=$(cat "${name}Theorems.specs.tmp")
  rm -f "${name}Theorems.specs.tmp"
  # Check that every recognized loaded Spec name was required above,
  # and that the own Spec name is present. This parser expects Rocq's
  # current one-name-per-line format; it ignores nonmatching lines.
  # The own-name check does not validate all other lines or formats.
  loaded=$(sed -n -E 's/^ *SimplifyPortAgainstModel\.([A-Za-z0-9_]+Spec)$/\1/p' "${name}Theorems.libraries.out")
  rm -f "${name}Theorems.libraries.out"
  own=no; others=
  for module in $loaded; do
    [ "$module" != "${name}Spec" ] || own=yes
    case " $spec_modules " in
    *" $module "*) ;;
    *) others="$others $module" ;;
    esac
  done
  if [ "$own" != yes ] || [ -n "$others" ]; then
    echo "against-model: $proofs: of what Rocq loaded: ${name}Spec is named: $own; Spec files of the folder that were not required:${others:- none}. The definitions that were unfolded are not known to be all" >&2
    exit 2
  fi
  # Nothing is cut. grep counts the lines of what Rocq printed that have
  # three dots (-c): it writes the count, and ends with 0 if a line has
  # them, with 1 if none has, with another status if it failed. The count
  # goes to a variable and to no file: the status that is read is grep's
  # own. AT 1 THE SCRIPT GOES ON ONLY IF THE COUNT THAT GREP WROTE IS 0.
  status=0
  count=$(grep -c -F '...' "${name}Theorems.out") || status=$?
  case $status in
  0)
    # The lines, for the reader. The script stops whatever this grep
    # does.
    grep -n -F '...' "${name}Theorems.out" >&2 || true
    echo "against-model: $proofs: the lines above, of what Rocq printed, have three dots ($count lines): its printer cut a statement (Printing Depth), and the text would not be whole" >&2
    exit 2
    ;;
  1)
    if [ "$count" != 0 ]; then
      echo "against-model: the status is 1 on what Rocq printed for $proofs, and the count that grep wrote is not 0 ('$count'): it is not known whether a statement is cut" >&2
      exit 2
    fi
    ;;
  *)
    echo "against-model: grep failed (status $status) on what Rocq printed for $proofs: it is not known whether a statement is cut" >&2
    exit 2
    ;;
  esac
  cat "${name}Theorems.out"
  cat "${name}Theorems.out" >> THEOREMS.txt
  rm -f "${name}Theorems.out"
}
: > THEOREMS.txt
if [ "$jobs" = 1 ]; then
  for proofs in *Proofs.v; do
    write_check "$proofs"
    run_check "$proofs"
    read_check "$proofs"
  done
else
  # The check files first, every one; then Rocq on them, $jobs at a time
  # under make (no check file requires another); then what Rocq printed
  # is read and printed, in the order of the names. So the text is that
  # of one file after the other. A file that is refused when its check
  # file is written ends the script here before a theorem is printed.
  echo "against-model: AGAINST_MODEL_JOBS is $jobs: the files of the theorems are checked $jobs at a time"
  for proofs in *Proofs.v; do
    write_check "$proofs"
  done
  # The command for one check file, in a script of its own: the
  # command of run_check, each name written as the shell has it here.
  # It reads Rocq's status, names the file if Rocq failed, and ends
  # with that status; FooTheorems.out has its name only when Rocq has
  # ended with 0.
  {
    echo 'set -eu'
    echo 'case "$1" in'
    echo '*/* | *[!A-Za-z0-9_.]*)'
    echo '  echo "against-model: not a file of this directory, and not run: $1" >&2'
    echo '  exit 2'
    echo '  ;;'
    echo 'esac'
    echo 'case "$1" in'
    echo '?*Theorems.v) ;;'
    echo '*)'
    echo '  echo "against-model: not a check file (FooTheorems.v), and not run: $1" >&2'
    echo '  exit 2'
    echo '  ;;'
    echo 'esac'
    echo 'name=${1%Theorems.v}'
    echo 'proofs=${name}Proofs.v'
    echo 'status=0'
    echo '{'
    echo '  echo "==== the theorems of $proofs: each with its statement'\''s name, then its whole statement, then what it rests on ===="'
    printf '  %q ' "$ROCQ" compile -q -output-directory . "${libraries[@]}"
    echo '"$1" || status=$?'
    echo '} > "${name}Theorems.out.tmp"'
    echo 'if [ "$status" != 0 ]; then'
    echo '  echo "against-model: Rocq did not compile $1 (status $status)" >&2'
    echo '  exit "$status"'
    echo 'fi'
    echo 'mv "${name}Theorems.out.tmp" "${name}Theorems.out"'
  } > check-one.tmp
  # The file for make: no rule of make's own; FooTheorems.out for each
  # FooProofs.v of this directory, by name; how one OF THEM is made.
  {
    echo '.SUFFIXES:'
    echo 'OUTS := $(patsubst %Proofs.v,%Theorems.out,$(wildcard *Proofs.v))'
    echo 'all: $(OUTS)'
    echo '$(OUTS): %Theorems.out: %Theorems.v'
    printf '\t@bash check-one.tmp $<\n'
  } > checks.mk.tmp
  for proofs in *Proofs.v; do
    rm -f "${proofs%Proofs.v}Theorems.out"
  done
  # make, as in step 4: nothing of a make that may have started this
  # script and nothing that the environment gives every make. Its
  # status is read: `set -e` does not see Rocq under it.
  status=0
  env -u MAKEFLAGS -u MFLAGS -u MAKELEVEL -u GNUMAKEFLAGS -u MAKEFILES make -r -f checks.mk.tmp -j "$jobs" all || status=$?
  if [ "$status" != 0 ]; then
    echo "against-model: make ended with the status $status: a file of theorems was not checked (a line above, 'Rocq did not compile', names it, under Rocq's error)" >&2
    exit 1
  fi
  rm -f check-one.tmp checks.mk.tmp
  for proofs in *Proofs.v; do
    read_check "$proofs"
  done
fi
rm -f propositions.tmp
echo "against-model: the files of against_model/ are compiled, and the text above is in $out/THEOREMS.txt"
