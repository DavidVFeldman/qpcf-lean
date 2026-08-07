import Mathlib
import RequestProject.QPCF.Section7Corrected

/-!
# Theorem 7.1 as a "doubly infinite quadrant" statement

This file records the paper's headline application (Theorem 7.1 = Theorem 1.4, *collective
unboundedness*) in the concrete combinatorial form it is usually pictured in.

Arrange the partial quotients of the family `(aₙ)` in a table whose **rows** are indexed by
`n` (the sequence index) and whose **columns** are indexed by the depth `j` (the position of
the partial quotient inside the continued fraction of `aₙ`):

```
            j = 0     j = 1     j = 2   ...
  n = 1   PQ₀(a₁)   PQ₁(a₁)   PQ₂(a₁)  ...
  n = 2   PQ₀(a₂)   PQ₁(a₂)   PQ₂(a₂)  ...
  n = 3   PQ₀(a₃)   PQ₁(a₃)   PQ₂(a₃)  ...
   ...
```

The paper's assertion is that **any doubly infinite quadrant of this table has unbounded
entries**: fixing any lower-left corner `(N, J₀)` and looking at all rows `n ≥ N` and all
columns `j ≥ J₀`, the partial quotients `PQ_j(aₙ)` in that quadrant are unbounded.

This is *strictly weaker* than asking any individual row (a single number `aₙ`) to have
unbounded partial quotients — the classical, wide-open question for algebraic irrationals.
It is the "collective" statement, and it is exactly what the isomorphism machinery reaches:
because the governing series has **no terminating branch** (it is not a rational function of
`t`), its formal continued fraction accumulates non-constant polynomials beyond every fixed
depth (Lemma 5.2), and each such polynomial forces one column of the table to be unbounded
(Theorem 3.6(i)).

## Contents

* `doubly_infinite_quadrant_of_tendsto` — the general statement: if the real partial quotients
  of `(aₙ)` diverge in `n` at infinitely many depths, then every doubly infinite quadrant of
  the table has unbounded entries.  This is the honest core (it is `collective_unboundedness_of_tendsto`
  repackaged in quadrant form), built on a *satisfiable* hypothesis.
* `doubly_infinite_quadrant_ratPow` — the paper's concrete family `aₙ = ((n+1)/n)^α`,
  `α ∈ ℚ ∖ ℤ`.  The governing series `(1+t)^α` is irrational and has infinitely many pole
  depths (`ordered_pole_depths_infinite`); given the per-pole-depth real-stability input
  `hstab` (the residual analytic content isolated in `REMAINING_TO_VERIFY.md`), every doubly
  infinite quadrant of the `((n+1)/n)^α` table has unbounded partial quotients.

Both results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- **Collective unboundedness, "doubly infinite quadrant" form (general).**

If, for a real sequence `(aₙ)`, there are **infinitely many depths `J`** at which the `J`-th
real partial quotient `|realPQ J (aₙ)|` diverges as `n → ∞`, then **every doubly infinite
quadrant** `{(n, j) : n ≥ N, j ≥ J₀}` of the partial-quotient table contains arbitrarily
large entries: for every threshold `M` there are a row `n ≥ N` and a column `j ≥ J₀` with
`M < |PQ_j(aₙ)|`.

This is the paper's Theorem 7.1 (collective unboundedness) stated in table form; it is a
direct repackaging of `collective_unboundedness_of_tendsto`. -/
theorem doubly_infinite_quadrant_of_tendsto (a : ℕ → ℝ)
    (hinf : {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop}.Infinite)
    (N J₀ : ℕ) (M : ℝ) :
    ∃ n j : ℕ, N ≤ n ∧ J₀ ≤ j ∧ M < |realPQ j (a n)| := by
  -- The rows `n ≥ N` form an infinite set `S`.
  have hS : ({n : ℕ | N ≤ n}).Infinite := by simpa using Set.Ici_infinite N
  -- Collective unboundedness on `S`: infinitely many columns are unbounded over rows `n ≥ N`.
  have hcol := collective_unboundedness_of_tendsto a hinf {n : ℕ | N ≤ n} hS
  -- Pick a column `j > J₀` that is unbounded over those rows.
  obtain ⟨j, hjmem, hjgt⟩ := hcol.exists_gt J₀
  -- At that column, some row `n ≥ N` exceeds the threshold `M`.
  obtain ⟨n, hnN, hMn⟩ := hjmem M
  exact ⟨n, j, hnN, hjgt.le, hMn⟩

/-- **Collective unboundedness, "doubly infinite quadrant" form for `aₙ = ((n+1)/n)^α`.**

Let `α ∈ ℚ ∖ ℤ` (`hα : α.den ≠ 1`).  The governing series `(1+t)^α` is irrational
(`oneAddPow_not_isRat`) and has infinitely many pole depths
(`ordered_pole_depths_infinite`).  Given the per-pole-depth real-stability input `hstab` —
at every pole depth `J` the real partial quotient `|PQ_J(aₙ)|` diverges in `n` — **every
doubly infinite quadrant** of the partial-quotient table of the family `((n+1)/n)^α` has
unbounded entries.

The `hstab` hypothesis is the sole remaining analytic content (the ordered-floor analog of
Theorem 3.6(i) per residue class at the pole depths); the "infinitely many depths" and
"positive leading coefficient / non-degeneracy" inputs are already discharged
(`ordered_pole_depths_infinite`, `pval_ofractG_mem_Ioo`). -/
theorem doubly_infinite_quadrant_ratPow (α : ℚ) (hα : α.den ≠ 1)
    (hstab : ∀ J : ℕ, (ogaussG^[J] (oneAddPow α)).order < 0 →
        Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop)
    (N J₀ : ℕ) (M : ℝ) :
    ∃ n j : ℕ, N ≤ n ∧ J₀ ≤ j ∧ M < |realPQ j (ratPowSeq α n)| := by
  -- The pole depths are infinite and each is a diverging column.
  have hinf : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite := by
    apply Set.Infinite.mono (s := {J : ℕ | (ogaussG^[J] (oneAddPow α)).order < 0})
    · intro J hJ; exact hstab J hJ
    · exact ordered_pole_depths_infinite (oneAddPow_not_isRat hα)
  exact doubly_infinite_quadrant_of_tendsto (ratPowSeq α) hinf N J₀ M

end QPCF
