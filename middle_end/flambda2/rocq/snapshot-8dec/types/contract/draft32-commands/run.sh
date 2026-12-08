#!/bin/bash
# run.sh FILE.v : compile (or load, for Audit*.v) one file of this folder
# through compile.sh, and print the first status line. The log is FILE.log.
T=TEAM-FOLDER
cd $T
export NL_FLAGS=$T/tmp/NL/work/types-contract-draft-32/FLAGS-tip-trial-a1.txt
export NL_LIMIT=7
bash tmp/NL/work/types-contract-draft-32/compile.sh B1 types-contract-draft-32 "$1" 2>&1 | head -1
