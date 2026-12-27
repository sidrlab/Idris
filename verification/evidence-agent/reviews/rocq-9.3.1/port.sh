# Sourced by reproduce.sh and mutants.sh: what differs between Rocq 9.1.1 and
# 9.3.1 for the accepted files. Accepted files stay as they are; every change
# is made in memory or in the temporary build directory.
port_version='test "$(rocq c --print-version | cut -d'"' '"' -f1)" ='

# Replace the only occurrence of a string in the text of a variable.
replace() {   # variable old new
  local -n text=$1
  local rest=${text#*"$2"}
  [[ $rest != "$text" && $rest != *"$2"* ]] ||
    { echo "Not exactly one occurrence: $2" >&2; exit 1; }
  text=${text%%"$2"*}$3$rest
}

# "is" is a keyword since 9.3 (if g is c then t else e). IndependentW5 of the
# W5 definitions review uses it as a local name in two intro patterns.
port_IndependentW5() {   # in the build directory
  test "$(git hash-object --no-filters IndependentW5.v)" = 566dc8ba5b926bb44976ae7ea4aa7ecd810bf1e0
  cp IndependentW5.v IndependentW5.accepted
  sed -i 's/\[|i is IH\]/[|i its IH]/' IndependentW5.v
  test "$(diff IndependentW5.accepted IndependentW5.v | grep -c '^>')" = 2
  rm IndependentW5.accepted
  echo 'IndependentW5.v: local name "is" renamed in two intro patterns'
}
