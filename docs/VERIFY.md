# Verifying the pruned repository

`prune_repo.sh` reduces the estate from **358 files / 21.7 MB** to
**113 files / 2.2 MB** without removing any module that lake builds. This
document records what was checked statically, what must be checked by
building, and the two items that carry residual risk.

---

## What the prune does

| Step | Action | Count |
|---|---|---|
| 1 | Relocate `Example96.lean` → `RequestProject/QPCF/Example96.lean` | 1 file |
| 2 | Delete unreachable root `.lean` modules | 88 |
| 2b | Delete flattened duplicate directory `QPCF/` | 45 |
| 2c | Sweep remaining stray root `.lean` | ~47 |
| 3 | Delete embedded delivery tarballs | 4 (19.0 MB) |
| 4 | Delete historical design `.tex` and per-slice status `.md` | 54 |
| 5 | Delete scratch `.txt` logs and generator `.py` scripts | 11 |
| 6 | Write `.gitignore` | — |

Retained at root: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`,
`README.md`, `full_development.tex`, `QPCF_Standalone.lean`, and the four
library directories `RequestProject/`, `Forward/`, `Beta/`, `Gamma/`
(104 modules).

Set `KEEP_HISTORY=1` to move the design and status documents to
`docs/history/` instead of deleting them.

---

## Method: how "unreachable" was determined

The `lakefile.toml` declares five library targets:

```
RequestProject   globs = ["RequestProject.+"]
Forward          globs = ["Forward.+"]
Beta             globs = ["Beta.+"]
Gamma            globs = ["Gamma.+"]
QPCFStandalone   globs = ["QPCF_Standalone"]
```

Every `import` line in all 274 `.lean` files was parsed, module names resolved
against the package source root, and the transitive closure computed from those
targets. **104 modules are reachable; 170 are not.** Only unreachable modules
were deleted. Of the 170, ninety-five are byte-identical duplicates of library
files, produced by the archive flattening; the rest are superseded drafts,
scratch patches, and audit stubs that nothing imports.

---

## Static checks already performed

These were run on the pruned tree and all pass:

1. **No dangling imports.** Every `import` in every remaining module resolves
   to a file that is present. This is the strongest predictor of a successful
   build available without running lake.
2. **No live `sorry` in the libraries.** The single grep hit,
   `RequestProject/ConverseBridge.lean:278`, sits inside a block comment —
   verified by counting `/-` and `-/` delimiters before that line (24 opens,
   23 closes). It is the deliberately preserved, commented-out, refuted
   statement of `C4_governs_on_class`.
3. **All headline theorems still present**: `theorem_4_4_TR`,
   `theorem_4_4_beta`, `theorem_gamma`, `strict_chain`, `governingGaussIso`,
   `collective_unboundedness_ratPow_unconditional`.
4. **Every identifier cited in the paper resolves.** All 66 `\lean{...}`
   citations in `qpcf_unified.tex` name declarations that exist in the retained
   tree.

---

## Checks that require lake

Run from the pruned repository root:

```bash
lake exe cache get                 # Mathlib oleans
lake build                         # default target: RequestProject
lake build Forward Beta Gamma      # the other three libraries
lake build QPCFStandalone          # the consolidated single-file target
```

Then the audit targets, and the tree scan:

```bash
lake build Forward.Part3HeadlineAudit Beta.MainAudit Gamma.FinalAudit Gamma.InstancesAudit

grep -rnE '^[[:space:]]*sorry|:= sorry|by sorry' --include='*.lean' \
    RequestProject Forward Beta Gamma
```

The scan should return exactly one line — `ConverseBridge.lean:278`, inside the
comment described above — and nothing else.

Expected axiom prints, unchanged from the pre-prune estate:

```
'QPCF.theorem_4_4_TR' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.SCF_TR'_eq_govGenSubring' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Beta.theorem_4_4_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.theorem_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.strict_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Residual risk: two items

**1. The relocation of `Example96.lean` (moderate risk, high value).**

`governingGaussIso` — Gauss equivariance, cited as a theorem in the paper —
was defined only in root-level `Example96.lean`, which lies outside every lake
glob. It therefore built *only* inside the 11,097-line `QPCF_Standalone.lean`.
Its six imports are all `RequestProject.QPCF.*` library modules, so moving it
into `RequestProject/QPCF/` should make it a first-class library module with no
edit. **This is the one step that could fail to compile**, for instance through
a name collision with an existing declaration in that namespace. If
`lake build RequestProject.QPCF.Example96` fails, the fallback is to revert the
move and cite `QPCF_Standalone` as the theorem's home, which is where it was
already certified.

**2. Whether to keep `QPCF_Standalone.lean` (no risk, a choice).**

It is a lake target, `sorry`-free, imports only Mathlib, and duplicates the
whole development in one file. After step 1 it is mathematically redundant. It
is worth keeping as a single-file artifact a reader can compile without the
library structure; it is worth dropping if build time matters. Deleting it and
removing the `QPCFStandalone` stanza from `lakefile.toml` is safe — nothing
imports it.

---

## If a build fails

Deletions were confined to modules outside the import closure, so a failure
most likely means a module was reachable by a path the parser missed — for
instance an `import` written unusually. Recovering one file is enough:

```bash
git checkout HEAD~1 -- <path>
```

Work on a branch (`git checkout -b prune`) and keep the pre-prune commit until
all four libraries and the audits build.
