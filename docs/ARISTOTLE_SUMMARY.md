# Summary of changes for run f8032580-d288-4e55-bdd5-c3cfad650825
Receipt: the one attachment, **README.md**, was received.

**One item could not be completed as specified (VERIFY.md), and step 1's precondition did not hold. Details below. No `.lean` file was modified — the only content change in this session is the rename `prune_repo.sh → docs/prune_repo.sh`.**

**1. Branch/commit census — precondition not met.** The working tree does *not* carry the history described. `git log -1 --oneline` reported a single commit, `54e22bb Initial commit`, on branch `main`; there was no `prune` branch, and commits `6fad785` and `d4b231a` are not present in the repository (no other refs, and `git log --all` shows only that one commit). The *contents*, however, are the pruned tree: 114 files matching the `qpcf-pruned-6fad785.tar.gz` manifest byte-for-byte, except that the root `README.md` is already the attached file rather than the stub that tarball contains. I therefore created branch `prune` from that state and carried on; the branch is not merged to `main`.

**2. README.md** — the attached README was already in place at the repository root (verified by diff against the stub `README.md` inside `qpcf-pruned-6fad785.tar.gz`). No change was needed.

**3. docs/ — one of the two documents could not be restored.**
- `docs/prune_repo.sh` — done (`git mv` from the root; identical content).
- `docs/VERIFY.md` — **failed.** `git checkout d4b231a -- VERIFY.md` cannot run: commit `d4b231a` does not exist in this repository, and `VERIFY.md` exists nowhere on disk, in any git object, or in the pruned tarball (the prune script had deleted it from the tree). I did not reconstruct it. Consequence: the README's closing note referring to `docs/VERIFY.md` currently points at a file that is not in the tree; supplying `VERIFY.md` again would let it be placed in one step.

**4. Rebuild — all passed, job counts exactly as expected.** `lake build` → 8087 jobs; `lake build Forward Beta Gamma` → 8115; `lake build QPCFStandalone` → 8027; `lake build Forward.Part3HeadlineAudit Beta.MainAudit Gamma.FinalAudit Gamma.InstancesAudit` → 8092. No `lake clean` was run. Warnings only (linter), no errors.

**5. Scan — exactly one hit, the expected one:**
```
RequestProject/ConverseBridge.lean:278:  sorry
```
Confirmed inside the block comment that preserves the superseded `C4_governs_on_class` statement, closed by `-/` a few lines later.

**6. The five headline axiom prints, verbatim:**
```
'QPCF.theorem_4_4_TR' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.SCF_TR'_eq_govGenSubring' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Beta.theorem_4_4_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.theorem_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.strict_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(The `strict_chain` print comes from `Gamma/BeattyAudit.lean`, which is not among the four audit targets in step 4; it was built separately — 8092 jobs — to obtain it.)

**7. Commit and artifacts.** Committed on `prune` as **`fb3bb203dca7657ec3824b0de6c76b3b12ef53eb`** (`fb3bb20`), message "README, provenance docs to docs/", and pushed the branch; not merged to `main`. Tracked file count: **115** (105 `.lean`), 2.5 MB working tree. Tarball of the branch at the repository root: `qpcf-housekeeping-fb3bb20.tar.gz` (517 KB, 115 files under a `qpcf-pruned/` prefix, built with `git archive` from the commit); the stale `qpcf-pruned-6fad785.tar.gz`, which was untracked and ignored, was removed in favour of it.


# Summary of changes for run e385c0bd-cc20-4c41-8e56-e4bfd5489092
**Receipt: all three attachments received** — the estate archive `54e14035-0d54-453f-af7c-f8d83d548f60-aristotle.tar.gz`, `prune_repo.sh`, and `VERIFY.md`.

Everything built; no fork was triggered; nothing failed. No `.lean` proof content was modified at any point — the only change to any `.lean` file across the whole run is the 100%-identical rename of `Example96.lean` (confirmed by `git diff --diff-filter=M -- '*.lean'`, which is empty).

## 1. Import the estate — commit `d4b231a` on `main` ("import verified estate")

Extracted the archive and moved the contents of the single top-level `8f00557a-…-output-final_aristotle/` directory to the repository root. Result: **364 files, 21 MB, 285 `.lean` files**, with `lakefile.toml`, `Gamma/`, `Forward/`, `Beta/`, `RequestProject/` at top level. All 364 are tracked in the commit (the four embedded delivery tarballs had to be force-added, since the stub's `.gitignore` excluded `*.tar.gz`).

The 364 is the archive's own 361 files plus three that were already in the stub and are not in the archive: `prune_repo.sh`, `VERIFY.md`, `.gitignore`.

Two archive files were deliberately **not** allowed to overwrite the stub's copies:

- **`lake-manifest.json`** — the archive's manifest resolves the dependencies from git URLs, but this environment has the packages vendored under `.lake/packages` and its manifest is the path-based one that points at them. Taking the archive's version would have made dependency resolution reach for the network. This is the pre-existing source-path tear anticipated in step 2; keeping the local manifest is the layout repair, and it is the only deviation from "archive takes precedence". `lake` emits one harmless warning about it (`source kind (git/path) of dependency 'mathlib' changed`) and otherwise works.
- **`ARISTOTLE_SUMMARY.md`** — the archive carries a summary from a different, earlier run; the repository's copy is the previous run's census, which I was told not to edit, so it was left in place.

Everything else, including `lakefile.toml` (five targets: `RequestProject`, `Forward`, `Beta`, `Gamma`, `QPCFStandalone`) and `RequestProject/Main.lean`, came from the archive.

## 2. Baseline build — before pruning: **passed**

`lake exe cache get` (no files to download, 8010 already decompressed); `lake build` → *Build completed successfully (8086 jobs)*; `lake build Forward Beta Gamma` → *8115 jobs*; `lake build QPCFStandalone` → *8027 jobs*. No `lake clean` was run. Only linter warnings, no errors.

## 3. Branch and dry run

`git checkout -b prune`, then `bash prune_repo.sh` with no flag: **288 proposed actions**, exit 0, working tree unchanged. Nothing looked wrong: no `WARNING`, no `SKIPPED`, and the root `QPCF/` check reported **45 duplicates, 0 non-duplicates**. Breakdown: 1 relocation, 90 unreachable root modules, 1 `QPCF/` directory removal, 125 stray-root-`.lean` sweeps, 4 tarballs, 55 `.tex`/`.md`, 11 scratch artifacts, 1 `.gitignore` write. The 125 in step 2c is a dry-run artifact — the 90 files step 2 only *proposed* to delete are still present when 2c sweeps, so 90 of those are double-counted; in `--apply` mode 2c removes 35 further files.

## 4. Apply

`bash prune_repo.sh --apply`: exit 0, 90 root modules targeted, 45/45 duplicates removed, no warnings. **364 files / 21 MB → 114 files / 2.0 MB**, 285 → 105 `.lean` modules. Root retains `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `README.md`, `full_development.tex`, `QPCF_Standalone.lean`, `prune_repo.sh`, and the four library directories. (114 = the 113 predicted by VERIFY.md plus `prune_repo.sh`, which the script does not delete.)

Worth flagging: step 4 of the script deletes every root `*.md` except `README.md`, which includes `VERIFY.md` and `ARISTOTLE_SUMMARY.md`. Both remain in the `main` commit `d4b231a`, so nothing is lost.

## 5. Rebuild — all four commands and all four audit targets: **passed**

`lake build` → *8087 jobs* (one more than baseline: the relocated `Example96`); `lake build Forward Beta Gamma` → *8115 jobs*; `lake build QPCFStandalone` → *8027 jobs*; `lake build Forward.Part3HeadlineAudit Beta.MainAudit Gamma.FinalAudit Gamma.InstancesAudit` → *8092 jobs*.

## 6. Pre-answered fork: not triggered

`lake build RequestProject.QPCF.Example96` succeeds (*8036 jobs*). The relocation of `Example96.lean` into `RequestProject/QPCF/` compiles unedited, so `governingGaussIso` is now a first-class library module. No revert was needed.

## 7. Scan and prints

The tree scan returns **exactly one line**, the expected one:

```
RequestProject/ConverseBridge.lean:278:  sorry
```

Confirmed inside a block comment: 24 `/-` against 23 `-/` before line 278, and the surrounding text is the commented-out, deliberately preserved statement of `C4_governs_on_class`, closed by `-/` a few lines later.

The five headline axiom prints, verbatim:

```
'QPCF.theorem_4_4_TR' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.SCF_TR'_eq_govGenSubring' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Beta.theorem_4_4_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.theorem_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPCF.Gamma.strict_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All five are as expected; none names `sorryAx`.

## 8. Report

- Import commit on `main`: **`d4b231a8c6c9c23bb0774faf1af284de857098bc`** — 364 files.
- Prune commit on `prune`: **`6fad785a2d067ced67d1e47917b063736177253c`** — 114 files, 2.0 MB, message summarizing the counts.
- Branch `prune` pushed to `origin`; **not merged to `main`**. Both branches are on the remote and the working tree is clean, checked out on `prune`.
- Tarball of the pruned tree: **`qpcf-pruned-6fad785.tar.gz`** at the repository root (511 KB compressed, 114 files under a `qpcf-pruned/` prefix, built with `git archive` from the prune commit). It is untracked, being covered by the new `.gitignore`.

The uploaded estate archive itself was moved out of the repository root after extraction, so that it does not sit inside the tree it contains; it was ignored by `.gitignore` and never committed, and step 3 of the prune would have targeted it in any case.
