import Mathlib
import RequestProject.QPCF.GaussStructure
import RequestProject.QPCF.Stability
import RequestProject.QPCF.Governing

/-!
# Theorem 3.6(i): the formal stability bridge

This file assembles **Theorem 3.6(i)** of the paper — the precise bridge between the
*analytic* continued fraction of a governed real sequence and the *formal* predictions
coming from its governing Laurent series.

The classical (real) continued fraction is captured by the `realGauss` Gauss structure
`(ℝ, ℤ, ⌊·⌋, x ↦ 1/{x})` of `GaussStructure.lean`.  Its iterated Gauss map
`realGaussIter m x = Gᵐ x` produces the *real complete quotients*, whose floors
`realPQ m x = ⌊Gᵐ x⌋` are the *real partial quotients* `PQₘ`.

Given a real sequence `(aₙ)` governed by a Laurent series `L`, the paper's *formal
prediction* at depth `m` is `⌊Gᵐ (Aₙ)⌋`, where `Aₙ` is the Poincaré truncation of `L`
(the real approximant of the governing series) and `Gᵐ` is the **same** real Gauss
iteration applied to the prediction.  Theorem 3.6(i) states that, at each fixed depth
`m`, the real partial quotients agree with these formal predictions for all large `n`:

  `PQₘ(aₙ) = ⌊Gᵐ(Aₙ)⌋`  for all large `n`.

## Structure of the proof

The paper proves this by induction on `m`, tracking the approximation error at each step
of the continued fraction algorithm via two analytic estimates, both already formalized
in `Stability.lean`:

* `floor_stability` (Lemma 3.3): floors of nearby sequences coincide, provided the
  approximant stays a definite distance from `ℤ`;
* `inversion_stability` (Lemma 3.4): controls how the error propagates under `x ↦ 1/x`.

The single inductive step is `bridge_step`: from an error bound `|rₙ - Aₙ| = O(n^{-N})`
together with the non-degeneracy `c·n^{-M} ≤ {Aₙ} ≤ 1 - c·n^{-M}`, it deduces
(a) `⌊rₙ⌋ = ⌊Aₙ⌋` for large `n`, and
(b) the next-level error bound `|1/{rₙ} - 1/{Aₙ}| = O(n^{-(N-2M)})`.

`formal_stability_i` chains these steps to a fixed target depth `D`, and
`formal_stability_i_governs` specializes the initial hypothesis to Poincaré governance
(`Governs`) with the truncation `Aₙ = pval L N`.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-! ## The real Gauss iteration and real partial quotients -/

/-- The iterated **real** Gauss map `Gᵐ` on `ℝ` (the classical continued-fraction map
`x ↦ 1/{x}`, iterated `m` times), producing the real complete quotients. -/
noncomputable def realGaussIter (m : ℕ) (x : ℝ) : ℝ := (realGauss.gauss)^[m] x

/-- The `m`-th **real partial quotient** `PQₘ(x) = ⌊Gᵐ x⌋`. -/
noncomputable def realPQ (m : ℕ) (x : ℝ) : ℝ := (⌊realGaussIter m x⌋ : ℝ)

@[simp] theorem realGaussIter_zero (x : ℝ) : realGaussIter 0 x = x := rfl

theorem realGaussIter_succ (m : ℕ) (x : ℝ) :
    realGaussIter (m + 1) x = realGauss.gauss (realGaussIter m x) := by
  simp only [realGaussIter, Function.iterate_succ', Function.comp_apply]

/-- The real Gauss map is `x ↦ 1/{x}` (with the convention `1/0 = 0`). -/
theorem realGauss_gauss_eq (x : ℝ) : realGauss.gauss x = (Int.fract x)⁻¹ := by
  have h : realGauss.fract x = Int.fract x := by
    show x - realGauss.floor x = x - (⌊x⌋ : ℝ); rfl
  rw [GaussStructure.gauss, h, Ring.inverse_eq_inv']

theorem realGaussIter_succ_fract (m : ℕ) (x : ℝ) :
    realGaussIter (m + 1) x = (Int.fract (realGaussIter m x))⁻¹ := by
  rw [realGaussIter_succ, realGauss_gauss_eq]

/-! ## The inductive bridge step -/

/-
**Bridge step (one Gauss iteration).**  Let `rₙ` be a real complete quotient and `Aₙ`
its formal prediction, with error `|rₙ - Aₙ| ≤ C·n^{-N}` and non-degeneracy
`c·n^{-M} ≤ {Aₙ} ≤ 1 - c·n^{-M}` for large `n`.  If `2M < N` then:

* the floors agree eventually: `⌊rₙ⌋ = ⌊Aₙ⌋`; and
* the next-level error is controlled: `|1/{rₙ} - 1/{Aₙ}| ≤ C'·n^{-(N-2M)}` eventually.

This is one inductive step of Theorem 3.6(i), built from Lemma 3.3 (`floor_stability`)
and Lemma 3.4 (`inversion_stability`).
-/
theorem bridge_step (r A : ℕ → ℝ) (N M : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (h2 : 2 * M < N)
    (hclose : ∀ᶠ n : ℕ in atTop, |r n - A n| ≤ C / (n : ℝ) ^ N)
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ Int.fract (A n) ∧ Int.fract (A n) ≤ 1 - c / (n : ℝ) ^ M) :
    (∀ᶠ n : ℕ in atTop, ⌊r n⌋ = ⌊A n⌋) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
        |(Int.fract (r n))⁻¹ - (Int.fract (A n))⁻¹| ≤ C' / (n : ℝ) ^ (N - 2 * M) := by
  refine' ⟨ _, _ ⟩;
  · exact floor_stability r A N M c C hc ( by linarith ) hclose hnondeg;
  · convert inversion_stability ( fun n => Int.fract ( r n ) ) ( fun n => Int.fract ( A n ) ) N M c C hc hC _ _ _ using 1;
    · simp +zetaDelta at *;
      constructor <;> intro h <;> rcases h2 with h2 <;> simp_all +decide [ div_eq_mul_inv ];
      · refine' ⟨ h.choose, h.choose_spec.1, h.choose_spec.2.choose, fun n hn => le_trans ( h.choose_spec.2.choose_spec n hn ) _ ⟩;
        rw [ ← zpow_natCast, ← zpow_neg ] ; norm_num [ Nat.cast_sub h2.le ];
      · obtain ⟨ C', hC', a, ha ⟩ := h; use C', hC', a; intros b hb; convert ha b hb using 1; rw [ ← zpow_natCast, ← zpow_neg ] ; rw [ Nat.cast_sub ( by linarith ) ] ; push_cast ; ring;
    · filter_upwards [ hnondeg, Filter.eventually_gt_atTop 0 ] with n hn hn' using ne_of_gt <| lt_of_lt_of_le ( by positivity ) hn.1;
    · filter_upwards [ hclose, hnondeg, Filter.eventually_gt_atTop 0, floor_stability r A N M c C hc ( by linarith ) hclose hnondeg ] with n hn hn' hn'' hn''';
      rw [ Int.fract, Int.fract ];
      grind;
    · filter_upwards [ hnondeg ] with n hn using le_trans hn.1 ( le_abs_self _ )

/-! ## The assembled bridge -/

/-
**Error propagation to fixed depth.**  Under the governance/non-degeneracy/budget
hypotheses of `formal_stability_i`, the error between the `m`-th real Gauss iterate of the
sequence and of the prediction is `O(n^{-Nsched m})` for every depth `m ≤ D`.  Proved by
induction on `m` using `bridge_step`.
-/
theorem formal_stability_i_err (a A0 : ℕ → ℝ) (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in atTop, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
      |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ C' / (n : ℝ) ^ Nsched m := by
  intro m hm; induction' m with m ih <;> simp_all +decide ;
  · exact ⟨ C, hC, hclose0 ⟩;
  · obtain ⟨ C', hC', a_1, ha_1 ⟩ := ih ( Nat.le_of_lt hm ) ; specialize hbud m ( Nat.le_of_lt hm ) ; specialize hsched m hm ; specialize hnondeg m ( Nat.le_of_lt hm ) ; simp_all +decide [ realGaussIter_succ_fract ] ;
    obtain ⟨ C'', hC'', a_2, ha_2 ⟩ := QPCF.bridge_step ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c C' hc hC' ( by linarith ) ( Filter.eventually_atTop.mpr ⟨ a_1, ha_1 ⟩ ) ( Filter.eventually_atTop.mpr hnondeg ) ; simp_all +decide [ div_eq_mul_inv ] ;
    exact ⟨ hC'', a_2, by obtain ⟨ a_3, ha_3 ⟩ := ha_2; exact ⟨ a_3 + 1, fun n hn => le_trans ( ha_3 n ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by norm_cast; exact pow_pos ( by linarith ) _ ) ( pow_le_pow_right₀ ( by norm_cast; linarith ) ( by omega ) ) ) a_2 ) ⟩ ⟩

/-
**Theorem 3.6(i) (formal stability, bridge form).**  Let `(aₙ)` be a real sequence
and `A0ₙ` the real prediction from the governing Laurent series (its Poincaré
truncation).  Suppose:

* (governance) `|aₙ - A0ₙ| ≤ C·n^{-N0}` for large `n`, where the initial precision `N0`
  is given by the schedule `Nsched 0 = N0`;
* (non-degeneracy, Lemma 5.1) at each depth `m ≤ D`, the fractional part of the `m`-th
  real Gauss iterate of the prediction stays a distance `≥ c·n^{-M m}` from `ℤ`;
* (error budget) the exponent schedule `Nsched` decreases by `2·M m` at each step and
  stays above `2·M m`.

Then for every depth `m ≤ D` the real partial quotient agrees with the formal
prediction for all large `n`:  `PQₘ(aₙ) = ⌊Gᵐ(A0ₙ)⌋`.
-/
theorem formal_stability_i (a A0 : ℕ → ℝ) (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in atTop, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, realPQ m (a n) = (⌊realGaussIter m (A0 n)⌋ : ℝ) := by
  intro m hm; by_cases h : 0 ≤ D <;> simp_all +decide [ QPCF.realPQ ] ;
  -- Apply `formal_stability_i_err` to obtain the level-`m` error bound.
  obtain ⟨Cm, hCm, herr⟩ : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ Cm / (n : ℝ) ^ Nsched m := by
    convert formal_stability_i_err a A0 D M Nsched c C hc hC hbud hsched ( by simpa using hclose0 ) ( by simpa using hnondeg ) m hm using 1
  generalize_proofs at *; (
  have := @bridge_step ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c Cm hc hCm ( hbud m hm ) herr ( by obtain ⟨ a, ha ⟩ := hnondeg m hm; exact Filter.eventually_atTop.mpr ⟨ a, ha ⟩ ) ; aesop;)

/-
**Theorem 3.6(i), governance form.**  Specialization of `formal_stability_i` to a
sequence `(aₙ)` that is Poincaré-governed (`Governs L a`, Definition 3.1) by a Laurent
series `L`.  The formal prediction is taken to be the Poincaré truncation
`A0ₙ = pval L (Nsched 0 - 1) n` of `L` to order `Nsched 0 - 1`, and the governance
hypothesis of `formal_stability_i` is supplied automatically from `Governs`.  Under the
non-degeneracy (Lemma 5.1) and error-budget conditions, the real partial quotients of
`(aₙ)` agree with the formal predictions `⌊Gᵐ(A0ₙ)⌋` for all large `n`.
-/
theorem formal_stability_i_governs (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧
        Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
  have := @formal_stability_i;
  contrapose! this;
  refine' ⟨ a, fun n => pval L ( Nsched 0 - 1 ) n, D, M, Nsched, c, _ ⟩;
  obtain ⟨ C, hC ⟩ := hgov ( Nsched 0 - 1 );
  refine' ⟨ Max.max C 0, hc, le_max_right _ _, hbud, hsched, _, _, _ ⟩ <;> simp_all +decide [ div_eq_mul_inv, zpow_neg ];
  exact ⟨ hC.choose, fun n hn => le_trans ( hC.choose_spec n hn ) ( mul_le_mul_of_nonneg_right ( le_max_left _ _ ) ( by positivity ) ) ⟩

end QPCF