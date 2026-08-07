import Mathlib
import RequestProject.QPCF.Section7
import RequestProject.QPCF.BinomialSeries
import RequestProject.QPCF.BinomialGoverns

/-!
# Theorem 7.1 for the paper's concrete family `aₙ = ((n+1)/n)^α`

`RequestProject.QPCF.Section7` proves the combinatorial/topological core of Theorem 7.1
(`theorem_7_1`) for a *general* irrational governing series `L` and any real sequence whose
real partial quotients satisfy the Theorem 3.6(i) formal-stability identity.

This file specializes it to the paper's actual family `aₙ = ((n+1)/n)^α` (`ratPowSeq α`),
`α ∈ ℚ ∖ ℤ`, whose governing series is the binomial series `(1+t)^α` (`oneAddPow α`).  Two of
the three concrete inputs the paper invokes are now discharged for this family:

* **irrationality** of the governing series `(1+t)^α` — `oneAddPow_not_isRat`
  (`RequestProject.QPCF.BinomialSeries`);
* **Poincaré governance** `Governs (oneAddPow α) (ratPowSeq α)` — `oneAddPow_governs`
  (`RequestProject.QPCF.BinomialGoverns`), i.e. `aₙ ∈ S` with governing family `(1+t)^α`.

The one remaining input is the **Theorem 3.6(i) formal-stability identity** `hstab`
(`realPQ J aₙ` eventually equals the formal partial-quotient value), which for this specific
`L = (1+t)^α` depends on the `L`-specific non-degeneracy data of its formal continued
fraction (positive leading coefficients of the fractional parts `{Gᵐ L}`); this is the
analytic input isolated in `REMAINING_TO_VERIFY.md`.

`collective_unboundedness_ratPow` states the conclusion with only `hstab` left as a
hypothesis; `α ∈ ℚ ∖ ℤ` enters solely through `hα : α.den ≠ 1`, which drives irrationality.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter HahnSeries
open scoped LaurentSeries

/-- **Theorem 7.1 (collective unboundedness), concrete family `aₙ = ((n+1)/n)^α`.**

For `α ∈ ℚ ∖ ℤ` (encoded as `hα : α.den ≠ 1`), the governing series `(1+t)^α = oneAddPow α`
is irrational (`oneAddPow_not_isRat hα`) and governs `aₙ = ratPowSeq α n = ((n+1)/n)^α`
(`oneAddPow_governs`).  Assuming the Theorem 3.6(i) formal-stability identity `hstab` for
this family, for **any** infinite set `S ⊆ ℕ` there are **infinitely many depths `J`** at
which `{PQ_J(a n) : n ∈ S}` is unbounded. -/
theorem collective_unboundedness_ratPow (α : ℚ) (hα : α.den ≠ 1) (K : ℕ)
    (hstab : ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
        realPQ J (ratPowSeq α n)
          = pval (afloorG (agaussG^[J] (oneAddPow α))) (K : ℤ) n)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  theorem_7_1 (oneAddPow α) (oneAddPow_not_isRat hα) (ratPowSeq α) K hstab S hS

/-- Companion record that the governing hypotheses of the concrete family are discharged:
`(1+t)^α` is irrational and governs `((n+1)/n)^α`. -/
theorem ratPow_irrational_and_governed (α : ℚ) (hα : α.den ≠ 1) :
    ¬ IsRat (oneAddPow α) ∧ Governs (oneAddPow α) (ratPowSeq α) :=
  ⟨oneAddPow_not_isRat hα, oneAddPow_governs α⟩

end QPCF
