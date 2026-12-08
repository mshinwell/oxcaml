#!/bin/bash
# compile-claims.sh WHO FOLDER FILE.v : compile one .v file of FOLDER (types-claims-at-the-model
# under tmp/NL/work) against the copy of the model that the gate of stage 205 built
# (tmp/C0/built-model-of-2edfb39838-1; NL_FLAGS=FILE names the flags of another copy: a folder
# made before 5 December holds files that are in the gate copy now, and needs
# NL_FLAGS=$T/tmp/C0/built-model-of-a-TRIAL-NOT-OF-A-GATE-the-queue-through-189-on-the-tip-1.FLAGS.txt), as one rocq
# process under nice -n 19. At most two such processes run at a time for the
# whole stream of the locations (two lock slots), and none starts while the
# memory available is under 35 GB; the team's count of open
# jobs is asked first (may-start.sh 5); a START row and an END row go to the
# log of jobs. Nothing runs while tmp/NL/work/STOP or the team's PAUSE file
# is there. The output of rocq goes to FOLDER/FILE.log; the exit status is
# that of rocq (3: not started). A file whose name begins with Audit is
# not compiled: it is loaded by rocq repl -batch, for Print Assumptions.
[ $# = 3 ] || { echo "usage: compile.sh WHO FOLDER FILE.v"; exit 2; }
WHO=$1; FOLDER=$2; FILE=$3
T=TEAM-FOLDER
W=$T/tmp/NL/work
D=$W/$FOLDER
[ -f "$D/$FILE" ] || { echo "no file $D/$FILE"; exit 2; }
case "$FILE" in */*) echo "FILE is a name in FOLDER, not a path"; exit 2;; esac
if [ -e $W/STOP ] || [ -e $T/PAUSE ]; then echo "STOP or PAUSE is there: nothing is started"; exit 3; fi
exec 8>$W/locks/slot1 9>$W/locks/slot2
slot=
for i in $(seq 1 360); do
  if flock -n 8; then slot=8; break; fi
  if flock -n 9; then slot=9; break; fi
  sleep 10
done
[ -n "$slot" ] || { echo "no slot was free in an hour: nothing is started"; exit 3; }
ok=
for i in 1 2 3 4 5 6 7 8; do
  if $T/simplify-port/lead/bin/may-start.sh ${NL_LIMIT:-5} > $D/.may-start.$$ 2>&1; then ok=1; break; fi
  timeout 240 tail -F -n 0 $T/tmp/C0/machine/JOBS.log 2>/dev/null | head -n 1 > /dev/null
done
rm -f $D/.may-start.$$
[ -n "$ok" ] || { echo "may-start.sh ${NL_LIMIT:-5} said WAIT eight times: nothing is started; call again later"; exit 3; }
AV=0
for i in $(seq 1 180); do
  AV=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
  [ "$AV" -ge 35 ] && break
  sleep 10
done
[ "$AV" -ge 35 ] || { echo "the memory available is under 35 GB ($AV GB): nothing is started; call again later"; exit 3; }
if [ -e $W/STOP ] || [ -e $T/PAUSE ]; then echo "STOP or PAUSE is there: nothing is started"; exit 3; fi
$T/tmp/C0/machine/job-line.sh "locations-$WHO" START "locations-$WHO ($FOLDER/$FILE): rocq compile, one process under nice -n 19; may-start.sh ${NL_LIMIT:-5} said START" > /dev/null
OTHERS=
cd $D; export PATH=HOME-FOLDER/opam/oxcaml-dev/bin:$PATH
case "$FILE" in
  Audit*) /usr/bin/time -f 'peak %M KB' -o $D/${FILE%.v}.peak nice -n 19 bash TEAM-FOLDER/tmp/orch/run-capped.sh ${NL_GB:-8} ${NL_TIMEOUT:-900} TEAM-FOLDER/tmp/NL/work/bin/to-log.sh $D/${FILE%.v}.log HOME-FOLDER/opam/oxcaml-dev/bin/rocq repl -q -batch $(cat ${NL_FLAGS:-$T/tmp/C0/built-model-of-2edfb39838-1.FLAGS.txt}) $OTHERS -Q $D OxCamlFlambda2Types -l $D/$FILE > $D/${FILE%.v}.capped 2>&1; st=$?;;
  *) /usr/bin/time -f 'peak %M KB' -o $D/${FILE%.v}.peak nice -n 19 bash TEAM-FOLDER/tmp/orch/run-capped.sh ${NL_GB:-8} ${NL_TIMEOUT:-900} TEAM-FOLDER/tmp/NL/work/bin/to-log.sh $D/${FILE%.v}.log HOME-FOLDER/opam/oxcaml-dev/bin/rocq compile $(cat ${NL_FLAGS:-$T/tmp/C0/built-model-of-2edfb39838-1.FLAGS.txt}) $OTHERS -Q $D OxCamlFlambda2Types $D/$FILE > $D/${FILE%.v}.capped 2>&1; st=$?;;
esac
$T/tmp/C0/machine/job-line.sh "locations-$WHO" END "locations-$WHO ($FOLDER/$FILE): status $st$( [ $st = 98 ] && echo "; killed: memory (over ${NL_GB:-8} GB resident)"; [ $st = 99 ] && echo "; killed: time (over ${NL_TIMEOUT:-900} seconds)")" > /dev/null
echo "status $st; output in $D/${FILE%.v}.log"
tail -c 6000 $D/${FILE%.v}.log
exit $st
