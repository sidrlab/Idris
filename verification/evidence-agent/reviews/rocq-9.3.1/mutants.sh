#!/usr/bin/env bash
# The mutants of W1 and W3–W7 on Rocq 9.3.1. The cumulative scenario does not
# repeat them, so the accepted scenarios of these stages are run in full on
# their accepted revisions, with the changes of port.sh in memory.
# Usage: mutants.sh [stage...]   (default: 1 3 4 5 6 7)
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
reviews=verification/evidence-agent/reviews
# shellcheck source=port.sh
source "$here/port.sh"
export -f port_IndependentW5
test "$(rocq c --print-version | cut -d' ' -f1)" = 9.3.1
declare -A revision=(
  [1]=728d45831f35dae51e6232565ab7f8a16fd1baa3
  [3]=7872a909ecc2bc48386e81fa8ad9e794e0c9c472
  [4]=0652fdb6a5b1f6a56be6b77f13688a81a0237d61
  [5]=798199e37966dcab75013a296ed066f0f2599f58
  [6]=cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655
  [7]=2b549c32d711cdad83f9b09984fb609d51863401)
tmp=$(mktemp -d)
checkout=$tmp/checkout
trap 'git -C "$root" worktree remove --force "$checkout" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
[[ $# -gt 0 ]] || set -- 1 3 4 5 6 7
for n in "$@"; do
  sha=${revision[$n]:?no stage $n}
  script=$reviews/w$n/reproduce.sh
  [[ $n != 1 ]] || script=$reviews/w1-remediation/reproduce.sh
  printf '\n== W%s at %s: %s\n' "$n" "$sha" "$script"
  git -C "$root" worktree add --quiet --detach "$checkout" "$sha"
  scenario=$(cat "$checkout/$script")
  if (( n > 1 )); then replace scenario "$port_version 9.1.1" "$port_version 9.3.1"; fi
  if (( n >= 5 )); then
    replace scenario $'\ncd "$work"\n' $'\ncd "$work"\nport_IndependentW5\n'
  fi
  bash -c "$scenario" "w$n" "$checkout"
  git -C "$root" worktree remove --force "$checkout"
  echo "W$n on Rocq 9.3.1: PASS"
done
echo "ROCQ 9.3.1 MUTANTS PASS: stages $*"
