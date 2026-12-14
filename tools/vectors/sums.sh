#!/usr/bin/env bash
# Write vectors/SHA256SUMS, or check it.
#
#     tools/vectors/sums.sh
#     tools/vectors/sums.sh --check
#     tools/vectors/sums.sh --check <directory>
#
# SHA256SUMS holds the SHA-256 of every other regular file under vectors/, sorted by
# byte-order relative path (`sha256sum` format). Symlinks, special files, absolute paths,
# traversals, root `-` filenames, duplicates, missing files, and extra files are rejected.
set -euo pipefail

usage() {
  echo "usage: $0 [--check] [<directory of the vectors>]" >&2
  exit 2
}

die() {
  echo "error: $*" >&2
  exit 1
}

here=$(cd "$(dirname "$0")" && pwd)
check=false
if [[ ${1:-} == --check ]]; then
  check=true
  shift
fi
[[ $# -le 1 && ${1:-} != -* ]] || usage
vectors=${1:-$here/../../vectors}
list=SHA256SUMS

command -v sha256sum >/dev/null || die "no sha256sum"
[[ -d $vectors && ! -L $vectors ]] || die "no real directory $vectors"
cd "$vectors"
vectors=$(pwd)

# Reject any symlink or non-file/non-dir special entry anywhere under vectors/
# without piping into `grep -q` (which triggers SIGPIPE under `set -o pipefail`).
bad_type=$(find . -mindepth 1 \( -type l -o \( ! -type f ! -type d \) \) -printf x -quit)
[[ -z $bad_type ]] || die "$vectors contains a symlink or special file"

# Reject filenames or directory names containing newlines, backslashes, or root-level `-`.
bad_name=$(find . -mindepth 1 \( -name $'*\n*' -o -name '*\\*' -o -path './-' \) -printf x -quit)
[[ -z $bad_name ]] || die "an entry of $vectors has an unsafe name (newline, backslash, or '-')"

validate_list_format() {
  local file=$1
  while IFS= read -r line || [[ -n $line ]]; do
    [[ $line =~ ^[0-9a-f]{64}\ \ ([^/].*)$ ]] || die "malformed line in $file: $line"
    local rel=${BASH_REMATCH[1]}
    [[ $rel != "-" && "/$rel/" != */../* && "/$rel/" != */./* && $rel != *//* && $rel != *\\* ]] \
      || die "unsafe path in $file: $rel"
  done <"$file"
}

# Sorted unique relative paths of every regular file except SHA256SUMS itself.
sums() {
  find . -type f ! -path "./$list" -printf '%P\0' | LC_ALL=C sort -z -u | xargs -0 -r sha256sum --
}

work=$(mktemp -d)
tmp=""
trap 'rm -rf "$work" "${tmp:-}"' EXIT

if ! $check; then
  sums >"$work/sums"
  [[ -s $work/sums ]] || die "no files in $vectors"
  validate_list_format "$work/sums"
  tmp=$(mktemp "$vectors/.SHA256SUMS.tmp.XXXXXX")
  cp "$work/sums" "$tmp"
  mv -f "$tmp" "$vectors/$list"
  echo "wrote the sums of $(wc -l <"$vectors/$list") files to $vectors/$list"
  exit 0
fi

[[ -f $list && ! -L $list ]] || die "no regular file $list in $vectors"
validate_list_format "$list"

sums >"$work/sums"
[[ -s $work/sums ]] || die "no files in $vectors"
validate_list_format "$work/sums"

cmp -s "$work/sums" "$list" || {
  diff -u "$list" "$work/sums" || true
  die "$vectors/$list isn't the sums of the files: run tools/vectors/sums.sh"
}
echo "$vectors/$list has the sums of the $(wc -l <"$list") other files"
