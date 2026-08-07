import Mathlib
import RequestProject.QPCF.Section7Corrected

/-!
# Theorem 7.1 for `(1+t)^α`: reduction to the honest real continued-fraction inputs

`RequestProject.QPCF.Section7Corrected` reduces Theorem 7.1 for `aₙ = ((n+1)/n)^α` to a
hypothesis `hstab` phrased through the *ordered* single-Laurent-series Gauss map `ogaussG`.
That phrasing is not the paper's actual route: at a pole depth the ordered floor `ofloorG`
rounds only the **constant** term to an integer, while the paper's formal floor
(Definition 2.4 / Corollary 2.3) is the floor of the **whole** polynomial part
`⌊P(n)⌋` — an integer-valued *quasi-polynomial* in `n`, not a single Laurent series.  As a
consequence the ordered single-series Gauss iteration does **not** track the real continued
fraction of the truncated governing value at pole depths.

This file records the paper-faithful, `hint`-free reduction using **Theorem 3.6(i) in its
`⌊·⌋`-form** (`formal_stability_i_governs`): the real partial quotients of a Poincaré-governed
sequence equal `⌊Gᵐ(A0ₙ)⌋`, the floor of the real Gauss iteration of the truncated governing
value `A0ₙ = pval L n` (no formal-floor integrality input is required — the floor is manifestly
an integer).  Theorem 7.1 for `(1+t)^α` then reduces to two honest analytic facts about the
real continued fraction of `A0ₙ = pval ((1+t)^α) n`:

* **non-degeneracy** — each real Gauss iterate `Gᵐ(A0ₙ)` stays a definite distance from `ℤ`;
* **divergence** — at the depth `J` in question, `|Gᴶ(A0ₙ)| → ∞`.

These are exactly the paper's Section-7 inputs (via Lemma 5.1 non-degeneracy and Lemma 5.2
positive-degree). Establishing them for the specific value `A0ₙ = pval ((1+t)^α) n` for all
depths is the paper's per-residue-class quasi-polynomial continued-fraction analysis of
`(1+t)^α` (Construction 2.5 / Corollary 2.3 iterated); it is the sole remaining analytic
content and is documented in `REMAINING_TO_VERIFY.md`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- If `|x n| → ∞` then `|⌊x n⌋| → ∞`, since `|(⌊x⌋ : ℝ)| ≥ |x| - 1`. -/
theorem tendsto_abs_floor_atTop {x : ℕ → ℝ}
    (hx : Tendsto (fun n => |x n|) atTop atTop) :
    Tendsto (fun n => |(⌊x n⌋ : ℝ)|) atTop atTop := by
  have hb : ∀ n, |x n| - 1 ≤ |(⌊x n⌋ : ℝ)| := by
    intro n
    have hlt : |x n - (⌊x n⌋ : ℝ)| < 1 := by
      rw [show x n - (⌊x n⌋ : ℝ) = Int.fract (x n) from by rw [Int.fract]]
      rw [abs_of_nonneg (Int.fract_nonneg _)]; exact Int.fract_lt_one _
    have := abs_sub_abs_le_abs_sub (x n) ((⌊x n⌋ : ℝ))
    linarith
  exact tendsto_atTop_mono hb (hx.atTop_add tendsto_const_nhds)

/-- **Theorem 7.1 for `(1+t)^α`, reduced to the real continued-fraction inputs.**

Let `α ∈ ℚ`.  Fix a depth `J`, a precision schedule `M, Nsched` and constant `c > 0`
satisfying the paper's error-budget conditions (`hbud`, `hsched`).  Assume the two honest
analytic facts about the real continued fraction of the truncated governing value
`A0ₙ = pval ((1+t)^α) (Nsched 0 - 1) n`:

* `hnondeg` — each real Gauss iterate `Gᵐ(A0ₙ)` (`m ≤ J`) is a distance `≥ c·n^{-M m}` from
  `ℤ` (its fractional part lies in `[c·n^{-M m}, 1 - c·n^{-M m}]`);
* `hdiv` — at depth `J`, `|Gᴶ(A0ₙ)| → ∞`.

Then `|PQ_J(((n+1)/n)^α)| → ∞`.  This is Theorem 3.6(i) (`formal_stability_i_governs`,
which needs no integrality hypothesis) combined with `tendsto_abs_floor_atTop`. -/
theorem hstab_ratPow_of_realCF (α : ℚ) (J : ℕ)
    (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ J, 2 * M m < Nsched m)
    (hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)) ∧
          Int.fract (realGaussIter m (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m)
    (hdiv : Tendsto (fun n => |realGaussIter J (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)|) atTop atTop) :
    Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop := by
  have hstab := formal_stability_i_governs (ratPowSeq α) (oneAddPow α) (oneAddPow_governs α)
    J M Nsched c hc hbud hsched hnondeg J le_rfl
  have hgoal := tendsto_abs_floor_atTop hdiv
  refine hgoal.congr' ?_
  filter_upwards [hstab] with n hn
  rw [hn]

end QPCF
