import Mathlib
import RequestProject.QPCF.GaussStructure
import RequestProject.QPCF.Stability
import RequestProject.QPCF.Governing
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalContinuedFraction
import RequestProject.QPCF.DegreeDecrease
import RequestProject.QPCF.FormalStabilityI

/-!
# Theorem 3.6 (full): the formal stability theorem

This file completes **Theorem 3.6(i)** of the paper by identifying the *formal
predictions* used in `FormalStabilityI.lean` with the paper's *formal partial quotients*
`af_m` of Construction 2.5.

`FormalStabilityI.lean` proved that the real partial quotients of a governed sequence
`(aₙ)` eventually equal `⌊Gᵐ(A0ₙ)⌋`, where `A0ₙ = pval L K n` is the Poincaré truncation
of the governing series and `Gᵐ` is the *real* Gauss iteration.  What was missing is the
**commutation bridge**: that the real Gauss iteration applied to a sequence approximating
`L` tracks the *formal* Gauss iteration `Gᵐ L` on `Q((t))`, evaluated at `t = 1/n`:

  `realGaussIter m (aₙ) = pval (gaussIter m L) K n + O(n^{-q m})`.

Combined with floor stability this yields the paper's Theorem 3.6(i) in the sharp form

  `PQ_m(aₙ) = ⌊pval (gaussIter m L) K n⌋`  (for all large `n`),

and, under integer-valuedness of the formal partial quotients (Definition 3.2), the
literal identification with the formal partial quotient value

  `PQ_m(aₙ) = pval (af_m) K n`,  where `af_m = ⌊Gᵐ L⌋ = formalPartialQuotient m L`.

The hypotheses of the main theorem are exactly the paper's inputs: Poincaré governance
(Definition 3.1), non-degeneracy of the fractional parts of the formal complete quotients
(Lemma 5.1), integer-valuedness of the formal partial quotients (Definition 3.2), and the
finite error budget (the linear-in-`m` precision schedule `N0(m)` of the paper's Remark).
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-- Formal floor of the depth-`m` formal complete quotient (the polynomial part). -/
noncomputable def fFloor (L : ℚ⸨X⸩) (m : ℕ) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).floor (gaussIter m L)

/-- Formal fractional part of the depth-`m` formal complete quotient. -/
noncomputable def fFract (L : ℚ⸨X⸩) (m : ℕ) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).fract (gaussIter m L)

theorem gaussIter_split (L : ℚ⸨X⸩) (m : ℕ) :
    gaussIter m L = fFloor L m + fFract L m := by
  simp [fFloor, fFract, GaussStructure.fract]

theorem pval_gaussIter_split (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (n : ℕ) :
    pval (gaussIter m L) K n = pval (fFloor L m) K n + pval (fFract L m) K n := by
  rw [← pval_add, ← gaussIter_split]

/-- `G^{m+1} L = (fFract L m)⁻¹` (the formal Gauss step). -/
theorem fFract_inv_eq (L : ℚ⸨X⸩) (m : ℕ) :
    gaussIter (m + 1) L = (fFract L m)⁻¹ := by
  rw [gaussIter_succ', fFract, GaussStructure.gauss, Ring.inverse_eq_inv']

/-! ## `pval` helper lemmas -/

/-
The value of the constant Laurent series `1` at any nonnegative truncation order.
-/
theorem pval_one (N : ℤ) (hN : 0 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    pval (1 : ℚ⸨X⸩) N n = 1 := by
  rw [ pval_eq_finset_sum ];
  rw [ Finset.sum_eq_single 0 ] <;> norm_num;
  · grind;
  · linarith

/-
**Formal inverse product estimate.**  For a nonzero series `h` of `t`-adic order `s`
with `1 ≤ s ≤ K`, the product of the truncated values of `h⁻¹` and `h` at order `K`
differs from `1` by `O(n^{-(K - s + 1)})`.  Consequence of `pval_mul_sub_bigOpow`
(with `M = K`, `N = K - s`) and `pval_one`.
-/
theorem pval_inv_mul_sub (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s : ℕ) (hs1 : 1 ≤ s) (hsK : s ≤ K)
    (hord : h.order = (s : ℤ)) :
    BigOpow (fun n => pval (h⁻¹) (K : ℤ) n * pval h (K : ℤ) n - 1) (-((K : ℤ) - s + 1)) := by
  have h_inv_mul_cancel : ∀ᶠ n : ℕ in atTop, pval (h⁻¹ * h) ((K:ℤ) - s) n = 1 := by
    rw [ inv_mul_cancel₀ hh ] ; exact Filter.eventually_atTop.mpr ⟨ 1, fun n hn => pval_one _ ( by linarith ) _ ( by linarith ) ⟩ ;
  have h_pval_mul_sub : BigOpow (fun n => pval (h⁻¹) K n * pval h K n - pval (h⁻¹ * h) ((K:ℤ) - s) n) (-(K - s + 1)) := by
    convert QPCF.pval_mul_sub_bigOpow ( h⁻¹ ) h ( ( K : ℤ ) - s ) K _ _ _ using 1 <;> norm_num [ hord ];
    · rw [ QPCF.order_laurent_inv ] <;> norm_num [ hh, hord ];
    · linarith;
  obtain ⟨ C, hC ⟩ := h_pval_mul_sub;
  exact ⟨ C, by filter_upwards [ hC, h_inv_mul_cancel ] with n hn hn'; aesop ⟩

/-
**Formal inverse approximation.**  With `h` as above and a lower bound
`c·n^{-M'} ≤ pval h K n` on the value, the truncated value of `h⁻¹` approximates the
reciprocal of the truncated value of `h`, with error `O(n^{-(K - s + 1 - M')})`.
-/
theorem pval_inv_approx (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s M' : ℕ) (c : ℝ) (hc : 0 < c)
    (hs1 : 1 ≤ s) (hsK : s ≤ K) (hbud : M' + s ≤ K + 1) (hord : h.order = (s : ℤ))
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M' ≤ pval h (K : ℤ) n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |pval (h⁻¹) (K : ℤ) n - (pval h (K : ℤ) n)⁻¹| ≤ C / (n : ℝ) ^ (K - s + 1 - M') := by
  -- Let's obtain the constant C' from the previous lemma.
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop, |pval h⁻¹ (K : ℤ) n * pval h (K : ℤ) n - 1| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) := by
    obtain ⟨ C', hC' ⟩ := pval_inv_mul_sub h hh K s hs1 hsK hord;
    exact ⟨ Max.max C' 0, le_max_right _ _, hC'.mono fun n hn => le_trans hn <| mul_le_mul_of_nonneg_right ( le_max_left _ _ ) <| by positivity ⟩;
  refine' ⟨ C' / c, div_nonneg hC'.1 hc.le, _ ⟩;
  filter_upwards [ hlow, hC'.2, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; simp_all +decide [ div_div ];
  -- Using the fact that $|pval h (K : ℤ) n| \geq c / (n : ℝ) ^ M'$, we can bound the expression.
  have h_bound : |pval h⁻¹ (K : ℤ) n * pval h (K : ℤ) n - 1| / |pval h (K : ℤ) n| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) / (c / (n : ℝ) ^ M') := by
    gcongr;
    · exact mul_nonneg hC'.1 ( by positivity );
    · convert hn' using 2 ; ring;
    · exact le_trans hn ( le_abs_self _ );
  convert h_bound using 1;
  · rw [ ← abs_div, sub_div, mul_div_cancel_right₀ _ ( ne_of_gt <| lt_of_lt_of_le ( by positivity ) hn ) ];
    ring;
  · rw [ show ( K : ℤ ) - s + 1 = ( K - s + 1 - M' : ℕ ) + M' by omega ] ; norm_num [ zpow_add₀, zpow_sub₀, hn''.ne' ] ; ring;
    simp +decide [ hn''.ne' ]

/-
Under integer-valuedness of the formal floor value and non-degeneracy of the formal
fractional-part value, the real fractional part of the evaluated formal complete quotient
equals the formal fractional-part value.
-/
theorem int_fract_pval_gaussIter (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in atTop, Int.fract (pval (gaussIter m L) K n) = pval (fFract L m) K n := by
  filter_upwards [ ‹∀ᶠ n in atTop, ∃ z : ℤ, pval ( fFloor L m ) K n = z›, hnondeg, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
  rw [ pval_gaussIter_split ];
  obtain ⟨ z, hz ⟩ := hn; simp +decide [ hz ] ;
  exact ⟨ le_trans ( by positivity ) hn'.1, lt_of_le_of_lt hn'.2 ( sub_lt_self _ ( by positivity ) ) ⟩

/-- The distance of the evaluated formal complete quotient to `ℤ` is at least
`c·n^{-M'}` — the non-degeneracy input for floor stability. -/
theorem pval_dist_int (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ Int.fract (pval (gaussIter m L) K n) ∧
        Int.fract (pval (gaussIter m L) K n) ≤ 1 - c / (n : ℝ) ^ M' := by
  filter_upwards [int_fract_pval_gaussIter L m K c hc M' hint hnondeg, hnondeg] with n h1 h2
  rw [h1]; exact h2

/-! ## The commutation bridge -/

/-
**Commutation bridge (core of Theorem 3.6(i)).**  If a real sequence `r` approximates
the truncated governing series `pval L K n` to order `q 0`, then the real Gauss iteration
of `r` tracks the *formal* Gauss iteration `Gᵐ L`, evaluated at `t = 1/n`, with error
`O(n^{-q m})` for every depth `m ≤ D`.

The induction step reuses `bridge_step` (floor + inversion stability) together with the
formal-inverse approximation `pval_inv_approx`.

Hypotheses:
* `hbase` — the base approximation of `L` by `r` (from governance, Definition 3.1);
* `hne`, `hs`, `hsK`, `hs1` — non-termination and the `t`-adic orders `s m` of the formal
  fractional parts up to depth `D`;
* `hint` — integer-valuedness of the formal partial quotient values (Definition 3.2);
* `hnondeg` — non-degeneracy of the formal fractional-part values (Lemma 5.1);
* `hq`, `hqstep`, `hqK` — the finite error budget (the paper's precision schedule).
-/
theorem real_tracks_formal (L : ℚ⸨X⸩) (r : ℕ → ℝ) (D K : ℕ) (M s q : ℕ → ℕ) (c C0 : ℝ)
    (hc : 0 < c) (hC0 : 0 ≤ C0)
    (hbase : ∀ᶠ n : ℕ in atTop, |r n - pval L (K : ℤ) n| ≤ C0 / (n : ℝ) ^ q 0)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m < D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |realGaussIter m (r n) - pval (gaussIter m L) (K : ℤ) n| ≤
        C / (n : ℝ) ^ q m := by
  -- We proceed by induction on $m$.
  intro m hm
  induction' m with m ih;
  · grind +splitIndPred;
  · -- Apply the bridge step lemma to get the error bound for the next iteration.
    obtain ⟨C', hC', hbrid⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
      |(Int.fract (realGaussIter m (r n)))⁻¹ - (Int.fract (pval (gaussIter m L) (K : ℤ) n))⁻¹| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) := by
        obtain ⟨ C, hC₀, hC ⟩ := ih ( Nat.le_of_succ_le hm );
        have := @QPCF.bridge_step (fun n => realGaussIter m (r n)) (fun n => pval (gaussIter m L) (K : ℤ) n) (q m) (M m) c C hc hC₀ (by
        exact hq m ( Nat.le_of_succ_le hm )) hC (by
        apply_rules [ pval_dist_int ];
        linarith);
        exact this.2;
    -- Apply the inverse approximation lemma to get the error bound for the next iteration.
    obtain ⟨C'', hC'', hinv⟩ : ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ᶠ n : ℕ in atTop,
        |pval (gaussIter (m + 1) L) (K : ℤ) n - (pval (fFract L m) (K : ℤ) n)⁻¹| ≤ C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
          have := pval_inv_approx ( fFract L m ) ( hne m ( Nat.lt_of_succ_le hm ) ) K ( s m ) ( M m ) c hc ( hs1 m ( Nat.lt_of_succ_le hm ) ) ( hsK m ( Nat.lt_of_succ_le hm ) ) ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ) ] ) ( hs m ( Nat.lt_of_succ_le hm ) ) ( hnondeg m ( Nat.lt_of_succ_le hm ) |> Filter.Eventually.mono <| fun n hn => hn.1 );
          convert this using 6;
          rw [ fFract_inv_eq ];
    -- Combine the error bounds from the bridge step and the inverse approximation lemma.
    have h_combined : ∀ᶠ n : ℕ in atTop,
        |realGaussIter (m + 1) (r n) - pval (gaussIter (m + 1) L) (K : ℤ) n| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) + C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
          have h_combined : ∀ᶠ n : ℕ in atTop,
              Int.fract (pval (gaussIter m L) (K : ℤ) n) = pval (fFract L m) (K : ℤ) n := by
                apply int_fract_pval_gaussIter;
                exact hc;
                exact ‹∀ m ≤ D, ∀ᶠ n in atTop, ∃ z : ℤ, pval ( fFloor L m ) ( K : ℤ ) n = z› m ( Nat.le_of_succ_le hm );
                exact hnondeg m ( Nat.lt_of_succ_le hm );
          filter_upwards [ hbrid, hinv, h_combined, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' hn''';
          rw [ realGaussIter_succ_fract ];
          exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn, abs_le.mp hn', show ( Int.fract ( pval ( gaussIter m L ) ( K : ℤ ) n ) ) ⁻¹ = ( pval ( fFract L m ) ( K : ℤ ) n ) ⁻¹ by rw [ hn'' ] ], by linarith [ abs_le.mp hn, abs_le.mp hn', show ( Int.fract ( pval ( gaussIter m L ) ( K : ℤ ) n ) ) ⁻¹ = ( pval ( fFract L m ) ( K : ℤ ) n ) ⁻¹ by rw [ hn'' ] ] ⟩;
    refine' ⟨ C' + C'', add_nonneg hC' hC'', _ ⟩;
    filter_upwards [ h_combined, Filter.eventually_gt_atTop 0 ] with n hn hn';
    refine le_trans hn ?_;
    rw [ add_div ];
    gcongr;
    · exact_mod_cast hn';
    · exact le_tsub_of_add_le_left ( by linarith [ hqstep m ( Nat.lt_of_succ_le hm ) ] );
    · exact_mod_cast hn';
    · grind

/-! ## Theorem 3.6(i): sharp form -/

/-
**Theorem 3.6(i) (sharp form).**  For a sequence `(aₙ)` governed by `L` (with the
non-degeneracy, integrality and budget inputs of the paper), the real partial quotients
eventually equal the floor of the evaluated formal complete quotient `Gᵐ L`:

  `PQ_m(aₙ) = ⌊pval (gaussIter m L) K n⌋`.
-/
theorem full_stability_i_floor (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = (⌊pval (gaussIter m L) (K : ℤ) n⌋ : ℝ) := by
  intros m hm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter m (a n) - pval (gaussIter m L) (K : ℤ) n| ≤ C / (n : ℝ) ^ (q m) := by
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ n : ℕ in atTop, |a n - pval L (K : ℤ) n| ≤ C0 / (n : ℝ) ^ (q 0) := by
      obtain ⟨ C, hC ⟩ := hgov ( K : ℤ );
      refine' ⟨ Max.max C 0, le_max_right _ _, _ ⟩;
      filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' ; refine le_trans hn ?_ ; norm_cast ; norm_num [ hn'.ne' ];
      exact mul_le_mul ( le_max_left _ _ ) ( inv_anti₀ ( by positivity ) ( mod_cast Nat.pow_le_pow_right hn' hq0 ) ) ( by positivity ) ( by positivity );
    apply QPCF.real_tracks_formal;
    any_goals tauto;
    exact fun m hm => hnondeg m hm.le;
  have := QPCF.pval_dist_int L m ( K : ℤ ) c hc ( M m ) ( by tauto ) ( by tauto );
  filter_upwards [ this, hC.2, Filter.eventually_gt_atTop 0, QPCF.floor_stability ( fun n => realGaussIter m ( a n ) ) ( fun n => pval ( gaussIter m L ) ( K : ℤ ) n ) ( q m ) ( M m ) c C hc ( by linarith [ hq m hm ] ) hC.2 this ] with n hn hn' hn'' hn''';
  convert congr_arg Int.cast hn''' using 1

/-
**Theorem 3.6(i) (literal form).**  Under the same hypotheses, the real partial
quotient equals the *formal partial quotient value* `af_m(n) = pval (⌊Gᵐ L⌋) n`.
-/
theorem full_stability_i (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = pval (formalPartialQuotient m L) (K : ℤ) n := by
  intro m hm;
  have := full_stability_i_floor a L hgov D K M s q c hc hq0 hne hs hsK hs1 hq hqstep hqK ‹_› ‹_› m hm;
  filter_upwards [ this, int_fract_pval_gaussIter L m K c hc ( M m ) ( by
    grind +extAll ) ( by
    exact hnondeg m hm ) ] with n hn hn';
  rw [ hn, Int.fract ] at *;
  linarith! [ pval_gaussIter_split L m K n ]

end QPCF