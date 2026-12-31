#!/bin/sh
# The runs that compare: compare.sh OUT.jsonl PD PROTOTYPE KEEP. PROTOTYPE is another build of
# pudding, to be compared with PD.
set -e
here=$(dirname "$0")
out=$1 pd=$2 prototype=$3 keep=$4
go() { python3 "$here/run.py" --out "$out" --cap 120 --keep "$keep" "$@"; }
# How much the clock varies.
go --pd "$pd" --note repeated --repeat 3 --profile-jobs 0 --sizes 10,20,30,50 independent
go --pd "$pd" --note repeated --repeat 3 --profile-jobs 0 --sizes 1,2 documents orders
# Remembering what one round finds, and merging equal views once.
go --pd "$prototype" --note prototype --repeat 3 --profile-jobs 0 --sizes 10,20,30,50 independent
go --pd "$prototype" --note prototype --sizes 100 independent
go --pd "$prototype" --note prototype --sizes 0,10,20,50,100 fixed-plus-unrelated
go --pd "$prototype" --note prototype --sizes 1,2,4 documents orders rollout mesh
# First proofs only.
go --pd "$pd" --without support --jobs "" --sizes 10,20,30,50,100 independent fixed-plus-unrelated
go --pd "$pd" --without support --jobs "" --sizes 1,2,4 documents orders rollout mesh
go --pd "$pd" --without support --jobs "" --sizes 10,30 goals relations permissions inheritance
# Any unsatisfiable core instead of a small one.
go --pd "$pd" --without core --jobs "" --sizes 1,2,4 documents orders rollout mesh
go --pd "$pd" --without support,core --jobs "" --sizes 1,2,4 documents orders rollout mesh
