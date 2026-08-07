#!/usr/bin/env bash
# =============================================================================
# prune_repo.sh — reduce the QPCF Lean estate to a minimal, buildable,
# publishable repository.
#
# METHOD.  Every .lean module reachable by import-closure from the lake targets
# declared in lakefile.toml (globs RequestProject.+, Forward.+, Beta.+, Gamma.+,
# and the module QPCF_Standalone) is KEPT.  Everything else is removed.  The
# closure was computed by parsing every `import` line in the tree; 104 of 274
# modules are reachable.
#
# WHAT THIS SCRIPT CANNOT DO.  It does not run `lake`.  Treat the result as a
# proposal to be verified by the build recipe in VERIFY.md before pushing.
#
# USAGE.  Run from the repository root, on a branch:
#     git checkout -b prune
#     bash prune_repo.sh            # dry run: prints what it would do
#     bash prune_repo.sh --apply    # actually delete
# =============================================================================
set -euo pipefail

APPLY=0
[ "${1:-}" = "--apply" ] && APPLY=1

# Are we inside a git work tree?  If so, stage deletions; if not, plain rm/mv.
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then GIT=1; else GIT=0; fi

run() {
  if [ "$APPLY" = "1" ]; then eval "$@" || true; else echo "  would: $*"; fi
}
del() {  # del <path>
  if [ "$GIT" = "1" ]; then run "git rm -q -f '$1'"; else run "rm -f '$1'"; fi
}
mvf() {  # mvf <src> <dst>
  if [ "$GIT" = "1" ]; then run "git mv '$1' '$2'"; else run "mv '$1' '$2'"; fi
}

say() { printf '\n=== %s ===\n' "$1"; }

# ---------------------------------------------------------------------------
# 0. Sanity: are we in the right place?
# ---------------------------------------------------------------------------
if [ ! -f lakefile.toml ] || [ ! -d Gamma ] || [ ! -d Forward ]; then
  echo "ERROR: run this from the repository root (lakefile.toml, Gamma/, Forward/ expected)." >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# 1. RELOCATE the Gauss-category material into the library.
#
#    Example96.lean sits at the repository root, outside every lake glob, so
#    `governingGaussIso` (Gauss equivariance) currently builds ONLY inside the
#    11k-line QPCF_Standalone.lean.  Its six imports are all
#    RequestProject.QPCF.* modules, so it can live in the library unchanged.
#    After this move the theorem is a first-class library citizen.
# ---------------------------------------------------------------------------
say "1. relocating Example96.lean into the RequestProject library"
if [ -f Example96.lean ]; then
  if [ -f RequestProject/QPCF/Example96.lean ]; then
    echo "  note: RequestProject/QPCF/Example96.lean already exists; leaving both, resolve by hand"
  else
    mvf Example96.lean RequestProject/QPCF/Example96.lean
  fi
else
  echo "  note: Example96.lean not at root (already moved?)"
fi

# ---------------------------------------------------------------------------
# 2. DELETE unreachable .lean modules.
#
#    180 files: 95 are byte-identical duplicates of library files produced by
#    the archive flattening; the remainder are superseded drafts, scratch
#    patches, and audit stubs that nothing imports.  None is in the closure.
# ---------------------------------------------------------------------------
say "2. deleting unreachable .lean modules"
UNREACHABLE_LEAN=$(cat <<'EOF'
ArmA.lean
Assembly.lean
AsymEquiv.lean
Audit.lean
Base.lean
Beatty.lean
BeattyAudit.lean
BeattyNF.lean
BinomialGoverns.lean
BinomialSeries.lean
Capstone.lean
CaseA.lean
CaseB.lean
CaseBAudit.lean
Compactness.lean
Continuants.lean
ContinuousMapGauss.lean
Convergents.lean
Converse.lean
ConverseAnalytic.lean
ConverseBridge.lean
Corollary23.lean
Crux.lean
Definitions.lean
DegreeDecrease.lean
Density.lean
Equality.lean
Example11.lean
Example12.lean
Example95.lean
FieldLaurentGauss.lean
FinalAudit.lean
FormalContinuedFraction.lean
FormalGaussMap.lean
FormalStabilityFull.lean
FormalStabilityI.lean
Forward.lean
ForwardHelpers.lean
ForwardIrrational.lean
GaussCategory.lean
GaussExamples.lean
GaussStructure.lean
GaussTransport.lean
Germs.lean
GermsAudit.lean
Governing.lean
GoverningGeneral.lean
Instances.lean
InstancesAudit.lean
Kernel.lean
KernelAudit.lean
Laurent.lean
Main.lean
MainAudit.lean
MainAudit2.lean
OrderedFloor.lean
Part2.lean
Part2Audit.lean
Part3.lean
Part3Audit.lean
Part3Family.lean
Part3Final.lean
Part3Germs.lean
Part3HeadlineAudit.lean
PerClass.lean
PerResidueStability.lean
Profinite.lean
QPCF_All.lean
Reduction.lean
RigidityAudit.lean
Section7.lean
Section7Concrete.lean
Section7Half.lean
Section8Beatty.lean
Section8BooleanAlgebra.lean
Section8Growth.lean
Structure.lean
Termination.lean
armAU_stubs_proofs.lean
armA_transplant_audit.lean
chain_and_helpers.lean
final_assembly.lean
floor_pinning_elaborated.lean
gauss_syndetic_and_cells.lean
not_armBU_proof.lean
realization_decomposition.lean
refinement_assembly.lean
refinement_lemma.lean
sweep6_patch.lean
theorem_4_4_cf_fix.lean
EOF
)
n=0
while IFS= read -r f; do
  [ -z "$f" ] && continue
  if [ -f "$f" ]; then del "$f"; n=$((n+1)); fi
done <<< "$UNREACHABLE_LEAN"
echo "  ($n root modules targeted)"

# flattened duplicate package directory: root QPCF/ mirrors RequestProject/QPCF/
say "2b. removing the flattened root QPCF/ directory (45 duplicate modules)"
if [ -d QPCF ]; then
  d=0; s=0
  for f in QPCF/*.lean; do
    [ -e "$f" ] || continue
    b=$(basename "$f")
    if [ -f "RequestProject/QPCF/$b" ] && cmp -s "$f" "RequestProject/QPCF/$b"; then s=$((s+1)); else d=$((d+1)); echo "  WARNING: QPCF/$b is not a duplicate — inspect before deleting"; fi
  done
  echo "  ($s duplicates, $d non-duplicates)"
  if [ "$d" = "0" ]; then
    if [ "$GIT" = "1" ]; then run "git rm -r -q -f QPCF"; else run "rm -rf QPCF"; fi
  else
    echo "  SKIPPED: resolve the non-duplicates by hand, then rerun"
  fi
fi

# any remaining root-level .lean except the lake target
say "2c. sweeping any other stray root .lean"
for f in *.lean; do
  [ -e "$f" ] || continue
  case "$f" in
    QPCF_Standalone.lean) continue;;
  esac
  del "$f"
done

# ---------------------------------------------------------------------------
# 3. DELETE embedded delivery tarballs.
#
#    19 MB of the repository's 21.7 MB.  These are snapshots of the repository
#    inside the repository; they also carry the historical specification
#    documents that have repeatedly misled readers about which definitions are
#    current.
# ---------------------------------------------------------------------------
say "3. deleting embedded delivery tarballs (~19 MB)"
for f in *.tar.gz; do
  [ -e "$f" ] || continue
  del "$f"
done

# ---------------------------------------------------------------------------
# 4. ARCHIVE the historical design documents and per-slice status files.
#
#    23 .tex design documents and 33 status/summary .md files record the
#    construction of the development.  They are not sources.  Superseded design
#    .tex files are the documented cause of two misreadings of which definition
#    is current, so they must not sit at the root of a published repository.
#    Default: delete.  To keep them instead, set KEEP_HISTORY=1.
# ---------------------------------------------------------------------------
say "4. historical design documents and status files"
KEEP_HISTORY="${KEEP_HISTORY:-0}"
if [ "$KEEP_HISTORY" = "1" ]; then
  run "mkdir -p docs/history"
  for f in *.tex *.md; do
    [ -e "$f" ] || continue
    case "$f" in
      README.md|full_development.tex) continue;;
    esac
    mvf "$f" docs/history/
  done
  echo "  (moved to docs/history/ — set KEEP_HISTORY=0 to delete instead)"
else
  for f in *.tex *.md; do
    [ -e "$f" ] || continue
    case "$f" in
      README.md|full_development.tex) continue;;
    esac
    del "$f"
  done
  echo "  (deleted; full_development.tex and README.md retained)"
fi

# ---------------------------------------------------------------------------
# 5. DELETE scratch artifacts.
# ---------------------------------------------------------------------------
say "5. deleting scratch artifacts (.txt logs, generator scripts)"
for f in *.txt *.py; do
  [ -e "$f" ] || continue
  del "$f"
done
run "rm -rf notes"

# ---------------------------------------------------------------------------
# 6. .gitignore
# ---------------------------------------------------------------------------
say "6. writing .gitignore"
if [ "$APPLY" = "1" ]; then
  cat > .gitignore <<'EOF'
/.lake/
*.olean
*.ilean
*.tar.gz
*.aux
*.log
*.out
*.toc
EOF
else
  echo "  would: write .gitignore"
fi

say "done"
cat <<'EOF'

NEXT STEP — verification is mandatory; this script did not run lake.

    lake build                       # default target: RequestProject
    lake build Forward Beta Gamma    # the other three libraries
    lake build QPCFStandalone        # the consolidated single-file target

  then the audit targets, and the scan:

    grep -rnE '^[[:space:]]*sorry|:= sorry|by sorry' --include='*.lean' \
        RequestProject Forward Beta Gamma

  See VERIFY.md for the full recipe, the expected axiom prints, and the two
  items that carry residual risk.
EOF
