#!/bin/sh
# Every scaling run, one after the other. Takes hours.
# all.sh OUT.jsonl [flags for run.py, such as --pd PATH --keep DIR]
set -e
here=$(dirname "$0")
out=$1
shift
go() { python3 "$here/run.py" --out "$out" "$@"; }
go "$@" --cap 300 --sizes 5,10,20,30,50,100,200 independent
go "$@" --cap 300 --sizes 1,2,4,9,19 documents
go "$@" --cap 300 --sizes 1,2,4,8,16 orders
go "$@" --cap 300 --sizes 1,3,6,12,23 rollout
go "$@" --cap 300 --sizes 2,5,11,22,44 mesh mesh-open
go "$@" --cap 120 --sizes 0,5,10,20,30,50,100 fixed-plus-unrelated
go "$@" --cap 120 --sizes 5,10,20,30,40,50,60,100 chain
go "$@" --cap 45 --sizes 5,10,20,30,50,100 \
    independent-unsealed independent-unframed independent-open independent-inventory \
    halves-apart halves-joined hub goals chain-contracts tree diamonds \
    relations permissions inheritance machine
