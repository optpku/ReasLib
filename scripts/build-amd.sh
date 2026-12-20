#!/usr/bin/env bash
# Submit focused or full ReasLib builds from the shared checkout.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage
  scripts/build-amd.sh [--then-full] ReasLib.Subject.Module [more modules ...]
  scripts/build-amd.sh [--then-full] ReasLib/Subject/Module.lean [more files ...]
  scripts/build-amd.sh --full

--then-full schedules a full build only if the focused build passes.
Focused checks verify the selected files and Lake configuration.
A full build also checks for changes across the shared source tree.
Logs are written to .lake/build-logs/. Run from any directory.
EOF
}

# Limit submission-time reads to the requested files and project configuration.
build_input_hash() {
  local module
  local -a files=(ReasLib.lean lean-toolchain lakefile.lean lake-manifest.json)
  for module in "$@"; do
    module=${module#+}
    files+=("${module//.//}.lean")
  done
  sha256sum -- "${files[@]}" | sha256sum | cut -d' ' -f1
}

# Use the checkout's clock for the full-tree check. On filesystems that
# round ctime to seconds, wait for a new tick before submitting either job.
full_build_cutoff() (
  local marker stamp
  marker=$(mktemp .lake/build-logs/.submit.XXXXXXXX)
  trap 'rm -f -- "$marker"' EXIT
  stamp=$(date -d "$(stat -c %z -- "$marker")" +%s.%N)
  if [[ $stamp == *.000000000 ]]; then
    for ((attempt=0; attempt<30; attempt++)); do
      sleep 0.1
      touch -- "$marker"
      if (( $(stat -c %Z -- "$marker") > ${stamp%.*} )); then
        printf '%s\n' "$stamp"
        return 0
      fi
    done
    echo 'Could not establish a new timestamp on the shared filesystem.' >&2
    return 75
  fi
  printf '%s\n' "$stamp"
)

if [[ ${1:-} == --worker ]]; then
  [[ ${SLURM_JOB_PARTITION:-} == AMD && -n ${SLURM_JOB_ID:-} ]] || exit 64
  (( $# >= 5 )) && [[ $3 =~ ^[0-9]{10}[.][0-9]{9}$ && $4 =~ ^[a-f0-9]{64}$ ]] || exit 64
  [[ $5 == full || ( $5 == focus && $# -gt 5 ) ]] || exit 64
  cd -- "$2"
  submitted=$3
  expected=$4
  kind=$5
  shift 5
  selected=("$@")
  if [[ $kind == full ]]; then set --; fi
  trap 'printf "job=%s exit=%s finished=%s\n" "$SLURM_JOB_ID" "$?" "$(date -Is)"' EXIT
  printf 'job=%s submitted=%s checkout=%s\n' "$SLURM_JOB_ID" "$submitted" "$PWD"
  exec 9>>.lake/reaslib-build.lock
  if ! flock -n 9; then
    echo 'Another build holds the lock for this checkout.' >&2
    exit 75
  fi
  check_sources() {
    local changed
    if [[ $(build_input_hash "${selected[@]}") != "$expected" ]]; then
      echo 'A requested file or the Lake configuration changed. Resubmit the build.' >&2
      exit 75
    fi
    # Leave unrelated branches alone during a focused build. Both jobs in a
    # --then-full pair use the same timestamp and the same input hashes.
    if [[ $kind == full ]]; then
      changed=$(find ReasLib -newerct "@$submitted" -print -quit)
      if [[ -n $changed ]]; then
        printf 'Source tree changed after submission (%s). Resubmit the build.\n' "$changed" >&2
        exit 75
      fi
    fi
  }
  check_sources
  ulimit -Sn "$(ulimit -Hn)"
  unset LEAN_PATH LEAN_SRC_PATH
  export ELAN_TOOLCHAIN="$(<lean-toolchain)"
  export LEAN_NUM_THREADS=$((SLURM_CPUS_PER_TASK < 3 ? 1 : SLURM_CPUS_PER_TASK / 3))
  export GIT_TERMINAL_PROMPT=0
  date -Is
  hostname
  printf 'toolchain=%s threads=%s\n' "$ELAN_TOOLCHAIN" "$LEAN_NUM_THREADS"
  lean --version
  lake --version
  printf 'lake build'
  if (( $# )); then printf ' %q' "$@"; fi
  printf '\n'
  lake build "$@"
  check_sources
  exit 0
fi

root=$(cd "$(dirname "${BASH_SOURCE[0]}")"/.. && pwd -P)
cd "$root"
full=false
follow=false
case ${1:-} in
  -h|--help) usage; exit 0 ;;
  --full) full=true; shift ;;
  --then-full) follow=true; shift ;;
esac
if { "$full" && (( $# != 0 )); } || { ! "$full" && (( $# == 0 )); }; then
  usage >&2
  exit 64
fi

if [[ ! -s lean-toolchain || ! -s lakefile.lean || ! -s lake-manifest.json || ! -s ReasLib.lean ]]; then
  echo 'Incomplete checkout. Check lean-toolchain, lakefile.lean, lake-manifest.json and ReasLib.lean.' >&2
  exit 64
fi
targets=()
for arg in "$@"; do
  name=${arg#+}
  name=${name#./}
  if [[ $name == */* ]]; then
    if [[ $name != ReasLib/*.lean || ${name%.lean} == *.* ]]; then
      printf 'Expected a .lean file under ReasLib/. Got %q\n' "$arg" >&2
      exit 64
    fi
    name=${name%.lean}
    name=${name//\//.}
  fi
  if [[ $name != ReasLib.* || $name == *..* || $name == *[[:space:]:@+]* || ! -f ${name//.//}.lean ]]; then
    printf 'Expected an existing module under ReasLib/. Got %q\n' "$arg" >&2
    exit 64
  fi
  targets+=("+$name")
done

mkdir -p .lake/build-logs
if "$full" || "$follow"; then
  submitted=$(full_build_cutoff)
else
  submitted=$(date +%s.%N)
fi
expected=$(build_input_hash "${targets[@]}")
submit() {
  local kind=$1 cpus=$2 mem=$3 limit=$4 parent=$5 id
  local -a deps=()
  if [[ -n $parent ]]; then
    deps=("--dependency=afterok:$parent" --kill-on-invalid-dep=yes)
  fi
  id=$(sbatch --parsable --partition=AMD --nodes=1 --ntasks=1 --cpus-per-task="$cpus" \
    --mem="$mem" --time="$limit" --job-name="reas-$kind" --chdir="$root" \
    --output="$root/.lake/build-logs/amd-%j.log" "${deps[@]}" \
    "$root/scripts/build-amd.sh" --worker "$root" "$submitted" "$expected" "$kind" "${targets[@]}")
  job=${id%%;*}
  [[ $job =~ ^[0-9]+$ ]] || { printf 'Unexpected sbatch output %q\n' "$id" >&2; exit 1; }
  printf '%s job %s    %s/.lake/build-logs/amd-%s.log\n' "$kind" "$job" "$root" "$job"
}

job=''
if ! "$full"; then
  submit focus 36 170G 06:00:00 ''
fi
if "$full" || "$follow"; then
  submit full 144 635G 18:00:00 "$job"
fi
