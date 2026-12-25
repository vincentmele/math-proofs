#!/usr/bin/env bash
# Copy one paper's files, unedited, from the author's source repository into papers/<slug>/.
#
# usage: tools/copy_paper.sh <slug> <source-repo> <paper-dir> <package-commit>
#
#   <slug>            the folder under papers/ (it must exist), e.g. 2026-abcarmichael
#   <source-repo>     path to a git clone of the repository that holds the paper's source
#   <paper-dir>       the paper's folder inside <source-repo>, holding manuscript.tex and package/dist/
#   <package-commit>  the commit of <source-repo> whose <paper-dir>/package/dist/ is copied (a branch name is
#                     resolved to its full hash and recorded)
#
# What is copied (nothing is rebuilt and nothing is edited):
#   paper.pdf                <- <paper-dir>/package/dist/main.pdf at <package-commit>
#   tex/manuscript.tex       <- <paper-dir>/manuscript.tex at the SOURCE commit named in package/dist/BUILD-RECORD.txt
#   AI-DISCLOSURE.md         the paper's own section "AI assistance disclosure", copied verbatim from
#                            tex/manuscript.tex
#   SOURCE-COMMIT            the source commit, the package commit, and the SHA-256 of each copied file
# The script stops if the SHA-256 of main.pdf or of manuscript.tex differs from the one in BUILD-RECORD.txt.
# The manuscript is self-contained (its build script forbids \input, \include, \includegraphics and
# \bibliography), so tex/ holds the one file. Re-run it whenever a paper changes; then commit papers/<slug>/.
set -euo pipefail
slug="${1:?slug}"; repo="${2:?source repository}"; dir="${3:?paper folder in the source repository}"
pkg="${4:?package commit}"
dir="${dir%/}"
here="$(cd "$(dirname "$0")/.." && pwd)"
out="$here/papers/$slug"
[ -d "$out" ] || { echo "no folder papers/$slug" >&2; exit 2; }
pkgfull="$(git -C "$repo" rev-parse --verify "$pkg^{commit}")"
record="$(git -C "$repo" show "$pkgfull:$dir/package/dist/BUILD-RECORD.txt")"
src="$(printf '%s\n' "$record" | sed -n 's/^source commit: *\([0-9a-f]\{40\}\).*/\1/p')"
[ -n "$src" ] || { echo "no source commit in BUILD-RECORD.txt" >&2; exit 1; }
want_pdf="$(printf '%s\n' "$record" | awk '$2 == "main.pdf" {print $1}')"
want_tex="$(printf '%s\n' "$record" | awk '$2 == "manuscript.tex" {print $1}')"
mkdir -p "$out/tex"
git -C "$repo" show "$pkgfull:$dir/package/dist/main.pdf" > "$out/paper.pdf"
git -C "$repo" show "$src:$dir/manuscript.tex" > "$out/tex/manuscript.tex"
rm -f "$out/BUILD-RECORD.txt"
{
  echo "# AI assistance disclosure"
  echo
  echo "Verbatim from the paper (tex/manuscript.tex, section \"AI assistance disclosure\"):"
  echo
  echo '```latex'
  awk '/^\\section\*\{AI assistance disclosure\}/ {on=1} on && /^\\(section|begin\{thebibliography\}|end\{document\})/ && !/AI assistance disclosure/ {exit} on {print}' \
    "$out/tex/manuscript.tex" | sed -e :a -e '/^\n*$/{$d;N;ba' -e '}'
  echo '```'
} > "$out/AI-DISCLOSURE.md"
grep -q 'This work was carried out' "$out/AI-DISCLOSURE.md" || { echo "disclosure section not found" >&2; exit 1; }
got_pdf="$(sha256sum "$out/paper.pdf" | cut -d' ' -f1)"
got_tex="$(sha256sum "$out/tex/manuscript.tex" | cut -d' ' -f1)"
[ "$got_pdf" = "$want_pdf" ] || { echo "paper.pdf: sha256 $got_pdf, BUILD-RECORD says $want_pdf" >&2; exit 1; }
[ "$got_tex" = "$want_tex" ] || { echo "manuscript.tex: sha256 $got_tex, BUILD-RECORD says $want_tex" >&2; exit 1; }
{
  echo "source commit:  $src"
  echo "package commit: $pkgfull"
  echo "copied by tools/copy_paper.sh; files unedited"
  echo
  echo "paper.pdf and tex/manuscript.tex match the SHA-256 recorded in the package's BUILD-RECORD.txt"
  ( cd "$out" && sha256sum paper.pdf tex/manuscript.tex AI-DISCLOSURE.md )
} > "$out/SOURCE-COMMIT"
echo "copied $slug: source $src, package $pkgfull"
