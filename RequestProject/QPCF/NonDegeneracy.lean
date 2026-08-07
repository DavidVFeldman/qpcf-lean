import Mathlib
import RequestProject.QPCF.FormalStabilityFull

/-!
# Discharging the quantitative non-degeneracy hypothesis of Theorem 3.6(i)

The formal-stability route of `FormalStabilityI.lean` / `FormalStabilityFull.lean`
takes, as an *input*, a real-analytic non-degeneracy hypothesis on the evaluated formal
fractional parts:

  `c · n^{-M m} ≤ pval (fFract L m) K n ≤ 1 - c · n^{-M m}`  (for all large `n`),

for every depth `m ≤ D`.  This file **discharges** that hypothesis, reducing it to the
purely algebraic sign condition that each formal fractional part `{Gᵐ L}` has a *positive
leading coefficient*.

The formal fractional part `fFract L m = {Gᵐ L}` is a Laurent series supported on positive
exponents (`FormalGaussMap.order_fract_ge_one`), so when nonzero it has `t`-adic order
`s m ≥ 1` and its Poincaré evaluation behaves like

  `pval (fFract L m) K n = a_{s m} · n^{-s m} + O(n^{-(s m + 1)})`,

where `a_{s m} = (fFract L m).coeff (s m)` is the leading coefficient.  Hence
`pval (fFract L m) K n · n^{s m} → a_{s m}` and `pval (fFract L m) K n → 0`.  If
`a_{s m} > 0` these two limits give exactly the two-sided non-degeneracy bound with
`M m = s m` and `c = a_{s m} / 2` (uniformised over the finitely many depths `m ≤ D`).

The main results are:

* `pval_mul_pow_tendsto` / `pval_tendsto_zero` — the two asymptotics above;
* `pval_nondeg` — the per-series two-sided bound from a positive leading coefficient;
* `fFract_nondeg_uniform` — the uniform (over `m ≤ D`) non-degeneracy, matching the shape
  of the `hnondeg` input;
* `full_stability_i_of_pos_leading` — Theorem 3.6(i) with the real-analytic
  non-degeneracy input **replaced** by the algebraic positive-leading-coefficient
  condition.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped BigOperators LaurentSeries

/-! ## Asymptotics of the Poincaré evaluation of a positive-order series -/

/-
**Leading-term asymptotic.**  For a Laurent series `g` of `t`-adic order `s` with
`s ≤ K`, the Poincaré evaluation scaled by `n^s` converges to the leading coefficient:
`pval g K n · n^s → g.coeff s`.
-/
theorem pval_mul_pow_tendsto (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hsK : (s : ℤ) ≤ K) :
    Tendsto (fun n : ℕ => pval g K n * (n : ℝ) ^ s) atTop
      (nhds ((g.coeff (s : ℤ) : ℝ))) := by
  -- Since the series is finite, we can apply the limit to each term individually.
  have h_finite : ∀ᶠ n : ℕ in atTop, pval g K n * (n : ℝ) ^ s = ∑ k ∈ Finset.Icc (s : ℤ) K, (g.coeff k : ℝ) * (n : ℝ) ^ ((s : ℤ) - k) := by
    refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩;
    convert congr_arg ( · * ( n : ℝ ) ^ s ) ( QPCF.pval_eq_finset_sum g K n ) using 1;
    rw [ hord, Finset.sum_mul _ _ _ ] ; refine' Finset.sum_congr rfl fun x hx => _ ; rw [ mul_assoc, ← zpow_natCast, ← zpow_add₀ ( by positivity ) ] ; ring;
  rw [ Filter.tendsto_congr' h_finite ];
  convert tendsto_finset_sum _ fun k hk => ?_ using 1;
  case convert_9 => exact fun k => if k = s then ( g.coeff s : ℝ ) else 0;
  all_goals try infer_instance;
  · rw [ Finset.sum_eq_single ( s : ℤ ) ] <;> aesop;
  · split_ifs <;> simp_all +decide;
    convert tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero ( show ( s : ℤ ) - k < 0 by omega ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2;
    all_goals first | infer_instance | norm_num

/-
**Smallness of the evaluation.**  For a Laurent series `g` of positive `t`-adic order
`s ≥ 1`, its Poincaré evaluation tends to `0`.
-/
theorem pval_tendsto_zero (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hs1 : 1 ≤ s) :
    Tendsto (fun n : ℕ => pval g K n) atTop (nhds 0) := by
  have h_bound : ∃ C : ℝ, ∀ᶠ n in atTop, |pval g K n| ≤ C * (n : ℝ) ^ (-g.order : ℤ) := by
    convert QPCF.pval_bigOpow g K using 1;
  obtain ⟨ C, hC ⟩ := h_bound;
  refine' squeeze_zero_norm' _ _;
  use fun n => C * ( n : ℝ ) ^ ( -s : ℤ );
  · aesop;
  · convert tendsto_const_nhds.div_atTop ( tendsto_rpow_atTop ( by positivity : 0 < ( s : ℝ ) ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2 ; norm_cast ; norm_num;
    ring

/-
**Per-series non-degeneracy.**  If `g` has `t`-adic order `s` with `1 ≤ s ≤ K` and a
*positive* leading coefficient `g.coeff s > 0`, then its Poincaré evaluation stays a
definite (polynomially small) distance from both `0` and `1`:

  `c · n^{-s} ≤ pval g K n ≤ 1 - c · n^{-s}`   (for all large `n`),

with `c = g.coeff s / 2`.
-/
theorem pval_nondeg (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hs1 : 1 ≤ s) (hsK : (s : ℤ) ≤ K)
    (hpos : 0 < (g.coeff (s : ℤ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ s ≤ pval g K n ∧ pval g K n ≤ 1 - c / (n : ℝ) ^ s := by
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ s ≤ pval g K n := by
    have := QPCF.pval_mul_pow_tendsto g s K hord hsK;
    exact ⟨ ( g.coeff s : ℝ ) / 2, half_pos hpos, by filter_upwards [ this.eventually ( lt_mem_nhds <| half_lt_self hpos ), Filter.eventually_gt_atTop 0 ] with n hn hn'; rw [ div_le_iff₀ ( by positivity ) ] ; linarith ⟩;
  -- From pval_tendsto_zero and c/(n^s)-->0, we get pval(g, K, n) + c/(n^s)-->0, hence eventually pval(g, K, n) + c/(n^s) < 1.
  have h_upper : ∀ᶠ n : ℕ in atTop, pval g K n + c / (n : ℝ) ^ s < 1 := by
    have h_upper : Filter.Tendsto (fun n : ℕ => pval g K n + c / (n : ℝ) ^ s) Filter.atTop (nhds 0) := by
      convert Filter.Tendsto.add ( pval_tendsto_zero g s K hord hs1 ) ( tendsto_const_nhds.div_atTop _ ) using 2;
      · ring;
      · exact Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop;
    exact h_upper.eventually ( gt_mem_nhds zero_lt_one );
  exact ⟨ c, hc_pos, by filter_upwards [ hc, h_upper ] with n hn hn' using ⟨ hn, by linarith ⟩ ⟩

/-! ## Uniform non-degeneracy over all depths `m ≤ D` -/

/-
**Uniform non-degeneracy (Lemma 5.1, quantitative form).**  If for every depth
`m ≤ D` the formal fractional part `fFract L m` has `t`-adic order `s m` with
`1 ≤ s m ≤ K` and a positive leading coefficient, then there is a *single* constant
`c > 0` witnessing the two-sided non-degeneracy at every depth, with exponent
`M m = s m`.  This is exactly the `hnondeg` input required by `full_stability_i`.
-/
theorem fFract_nondeg_uniform (L : ℚ⸨X⸩) (D : ℕ) (K : ℤ) (s : ℕ → ℕ)
    (hs : ∀ m ≤ D, (fFract L m).order = (s m : ℤ))
    (hs1 : ∀ m ≤ D, 1 ≤ s m)
    (hsK : ∀ m ≤ D, (s m : ℤ) ≤ K)
    (hpos : ∀ m ≤ D, 0 < ((fFract L m).coeff (s m : ℤ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ s m ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ s m := by
  choose! C hC using fun m hm ↦ pval_nondeg ( fFract L m ) ( s m ) K ( hs m hm ) ( hs1 m hm ) ( hsK m hm ) ( hpos m hm );
  -- Choose `c` to be the minimum of the finitely many `C m` over `m ∈ Finset.range (D+1)`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ m ≤ D, c ≤ C m := by
    -- Since the set {C m | m ≤ D} is finite and nonempty, it must have a minimum element.
    obtain ⟨c, hc⟩ : ∃ c ∈ Set.image C (Finset.range (D + 1)), ∀ x ∈ Set.image C (Finset.range (D + 1)), c ≤ x := by
      exact ⟨ Finset.min' ( Finset.image C ( Finset.range ( D + 1 ) ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩, by simpa using Finset.min'_mem ( Finset.image C ( Finset.range ( D + 1 ) ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩, fun x hx => Finset.min'_le _ _ <| by simpa using hx ⟩;
    exact ⟨ c, by obtain ⟨ m, hm, rfl ⟩ := hc.1; exact hC m ( Finset.mem_range_succ_iff.mp hm ) |>.1, fun m hm => hc.2 _ <| Set.mem_image_of_mem _ <| Finset.mem_coe.mpr <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm ⟩;
  refine' ⟨ c, hc.1, fun m hm => _ ⟩;
  filter_upwards [ hC m hm |>.2, Filter.eventually_gt_atTop 0 ] with n hn hn' using ⟨ by simpa using hn.1.trans' ( div_le_div_of_nonneg_right ( hc.2 m hm ) ( by positivity ) ), by simpa using hn.2.trans ( sub_le_sub_left ( div_le_div_of_nonneg_right ( hc.2 m hm ) ( by positivity ) ) _ ) ⟩

/-! ## Theorem 3.6(i) with the non-degeneracy input discharged -/

/-- **Theorem 3.6(i), with quantitative non-degeneracy discharged.**  This is the literal
form `full_stability_i`, but the real-analytic non-degeneracy hypothesis `hnondeg` has
been *replaced* by the purely algebraic condition `hpos`: each formal fractional part
`{Gᵐ L}` (for `m ≤ D`) has a positive leading coefficient.  The precision exponents are
taken to be the `t`-adic orders themselves (`M m = s m`).

For a sequence `(aₙ)` governed by `L`, the real partial quotients eventually equal the
formal partial quotient values:  `PQ_m(aₙ) = pval (formalPartialQuotient m L) K n`. -/
theorem full_stability_i_of_pos_leading (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (s q : ℕ → ℕ) (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m ≤ D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m ≤ D, s m ≤ K)
    (hs1 : ∀ m ≤ D, 1 ≤ s m)
    (hpos : ∀ m ≤ D, 0 < ((fFract L m).coeff (s m : ℤ) : ℝ))
    (hq : ∀ m ≤ D, 2 * s m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * s m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + s m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ)) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = pval (formalPartialQuotient m L) (K : ℤ) n := by
  obtain ⟨c, hc, hnondeg⟩ :=
    fFract_nondeg_uniform L D (K : ℤ) s hs hs1
      (fun m hm => by exact_mod_cast hsK m hm) hpos
  exact full_stability_i a L hgov D K s s q c hc hq0
    (fun m hm => hne m hm)
    (fun m hm => hs m hm.le)
    (fun m hm => hsK m hm.le)
    (fun m hm => hs1 m hm.le)
    hq hqstep hqK hint hnondeg

end QPCF