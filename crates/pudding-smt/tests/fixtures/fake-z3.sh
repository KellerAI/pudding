#!/bin/sh
# A stand-in for z3 that misbehaves on request: the first argument picks how.
checked=
[ "$1" = mute ] && exec sleep 60
while IFS= read -r line; do
  case "$line" in
    '(echo "'*) s=${line#*\"}; echo "${s%\"*}" ;;
    '(check-sat'*)
      case "$1" in
        hang) exec sleep 60 ;;
        crash) echo "about to fail" >&2; exit 7 ;;
        garbage) echo "(sat" ;;
        oom) echo '(error "out of memory")' ;;
        cancel) echo sat; checked=yes ;;
      esac ;;
    # As after a check that ran out of time: the next command is cancelled.
    '(push'*) [ -n "$checked" ] && echo '(error "line 1 column 7: push canceled")' ;;
    '(assert '*poison*) echo '(error "line 1 column 7: canceled")' ;;
    '(get-value'*) [ "$1" = cancel ] && echo '(error "line 1 column 7: canceled")' ;;
    '(get-model)') [ "$1" = crash ] && exit 7 ;;
  esac
done
