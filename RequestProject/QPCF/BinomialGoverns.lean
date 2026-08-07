import Mathlib
import RequestProject.QPCF.BinomialSeries
import RequestProject.QPCF.Governing

/-!
# Governance of `((n+1)/n)^α` by the binomial series `(1+t)^α` (Section 7 concrete input)

Section 7's application (`theorem_7_1`) is applied in the paper to the concrete family
`aₙ = ((n+1)/n)^α`, whose governing Laurent series is `(1+t)^α = oneAddPow α`
(`RequestProject.QPCF.BinomialSeries`).  This file discharges the **governance input**
`Governs (oneAddPow α) a`, i.e. Definition 3.1 (Poincaré governance) for this sequence:
for every order `N`,

`aₙ - ∑_{k ≤ N} (α choose k) n^{-k} = O(n^{-(N+1)})`.

Analytically this is just the Taylor/binomial expansion of `(1+x)^α` at `x = 1/n`:
`aₙ = (1 + 1/n)^α`, and the difference between the analytic function and the degree-`N`
partial sum of its binomial series is `O(|x|^{N+1})`
(`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` applied to
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`), which at `x = 1/n` gives `O(n^{-(N+1)})`.
The rational binomial coefficients `Ring.choose α k` and the real ones `Ring.choose (α:ℝ) k`
agree under `ℚ → ℝ` by `Ring.map_choose`.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Asymptotics Polynomial PowerSeries HahnSeries
open scoped LaurentSeries

/-- The paper's concrete sequence `aₙ = ((n+1)/n)^α` (real `rpow`). -/
noncomputable def ratPowSeq (α : ℚ) : ℕ → ℝ := fun n => (((n : ℝ) + 1) / (n : ℝ)) ^ (α : ℝ)

/-
The binomial series is a unit power series (constant term `1`), so its `t`-adic order
is `0`.
-/
theorem oneAddPow_order (α : ℚ) : (oneAddPow α).order = 0 := by
  refine' le_antisymm _ _;
  · refine' HahnSeries.order_le_of_coeff_ne_zero _;
    simp +decide [ oneAddPow, oneAddPowPS ];
    simp +decide [ ofPowerSeries ];
    simp +decide [ embDomain, HahnSeries.toPowerSeries ];
    grind;
  · -- The support of the series is contained in the non-negative integers, so the order is non-negative.
    have h_support : ∀ k : ℤ, k < 0 → (oneAddPow α).coeff k = 0 := by
      intro k hk; unfold oneAddPow;
      simp +decide [ ofPowerSeries ];
      simp +decide [ embDomain ];
      grind;
    grind +suggestions

/-- Coefficients of `(1+t)^α` at natural indices are the generalized binomial
coefficients. -/
theorem oneAddPow_coeff_nat (α : ℚ) (k : ℕ) :
    (oneAddPow α).coeff (k : ℤ) = Ring.choose α k := by
  rw [oneAddPow, LaurentSeries.coeff_coe_powerSeries]; exact oneAddPowPS_coeff α k

/-
The truncated Poincaré sum of `(1+t)^α` at order `N` written as a range-sum over the
real binomial coefficients.
-/
theorem pval_oneAddPow_eq (α : ℚ) (N n : ℕ) :
    pval (oneAddPow α) (N : ℤ) n
      = ∑ i ∈ Finset.range (N + 1), (Ring.choose α i : ℝ) * (n : ℝ) ^ (-(i : ℤ)) := by
  convert pval_eq_finset_sum ( oneAddPow α ) N n using 1;
  rw [ show ( Finset.Icc ( HahnSeries.order ( oneAddPow α ) ) ( N : ℤ ) ) = Finset.image ( fun i : ℕ => ( i : ℤ ) ) ( Finset.range ( N + 1 ) ) from ?_, Finset.sum_image ] <;> norm_num;
  · congr! 2;
    convert Ring.map_choose ( algebraMap ℚ ℝ ) α ‹_› |> Eq.symm;
    convert oneAddPow_coeff_nat α ‹_› using 1;
  · ext ( _ | i ) <;> simp +decide [ oneAddPow_order ]

/-
**The analytic core of governance.**  The difference between `((n+1)/n)^α` and the
degree-`N` partial sum of its binomial series is `O(n^{-(N+1)})`.  This is the binomial
Taylor remainder at `x = 1/n`.
-/
theorem ratPowSeq_sub_binom_bigOpow (α : ℚ) (N : ℕ) :
    BigOpow (fun n => ratPowSeq α n
        - ∑ i ∈ Finset.range (N + 1), (Ring.choose α i : ℝ) * (n : ℝ) ^ (-(i : ℤ)))
      (-((N : ℤ) + 1)) := by
  have h_taylor : HasFPowerSeriesAt (fun x : ℝ => (1 + x) ^ (α : ℝ)) (binomialSeries ℝ (α : ℝ)) 0 := by
    have := @Real.one_add_rpow_hasFPowerSeriesOnBall_zero;
    exact this.hasFPowerSeriesAt;
  have h_taylor_remainder : ∃ C > 0, ∀ᶠ y in nhds 0, |(1 + y) ^ (α : ℝ) - ∑ i ∈ Finset.range (N + 1), (Ring.choose (α : ℝ) i : ℝ) * y ^ i| ≤ C * |y| ^ (N + 1) := by
    have := h_taylor.isBigO_sub_partialSum_pow ( N + 1 );
    rw [ Asymptotics.isBigO_iff' ] at this;
    simp_all +decide [ _root_.binomialSeries, FormalMultilinearSeries.partialSum ];
    simpa only [ mul_comm ] using this;
  obtain ⟨ C, hC₀, hC ⟩ := h_taylor_remainder;
  refine' ⟨ C, _ ⟩;
  filter_upwards [ hC.filter_mono ( show Filter.Tendsto ( fun n : ℕ => ( n : ℝ ) ⁻¹ ) Filter.atTop ( nhds 0 ) from tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ), Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ abs_inv, zpow_neg, mul_comm ];
  convert hn using 1;
  · unfold ratPowSeq; norm_num [ add_div, hn'.ne' ] ;
  · group

/-- Governance at a natural-number order `N`. -/
theorem oneAddPow_governs_natOrder (α : ℚ) (N : ℕ) :
    BigOpow (fun n => ratPowSeq α n - pval (oneAddPow α) (N : ℤ) n) (-((N : ℤ) + 1)) := by
  obtain ⟨C, hC⟩ := ratPowSeq_sub_binom_bigOpow α N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rwa [pval_oneAddPow_eq α N n]

/-
**Poincaré governance of `((n+1)/n)^α` by `(1+t)^α`** (Definition 3.1).  This discharges
the governance input for `theorem_7_1` applied to the paper's concrete family.
-/
theorem oneAddPow_governs (α : ℚ) : Governs (oneAddPow α) (ratPowSeq α) := by
  intro N
  by_cases hN : 0 ≤ N;
  · convert oneAddPow_governs_natOrder α ( Int.toNat N ) using 1; all_goals cases N <;> aesop;
  · -- Since `N < 0`, we have `pval (oneAddPow α) N n = 0` for all `n`.
    have hpval_zero : ∀ n : ℕ, pval (oneAddPow α) N n = 0 := by
      intro n; rw [ pval_eq_finset_sum ] ;
      rw [ Finset.Icc_eq_empty ] <;> norm_num ; linarith [ oneAddPow_order α ];
    -- Since `ratPowSeq α n` tends to `1` as `n → ∞`, it is eventually bounded.
    have h_ratPowSeq_bounded : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |ratPowSeq α n| ≤ C := by
      have h_ratPowSeq_bounded : Filter.Tendsto (fun n : ℕ => ratPowSeq α n) Filter.atTop (nhds 1) := by
        have h_lim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) / n) ^ (α : ℝ)) Filter.atTop (nhds (1 ^ (α : ℝ))) := by
          norm_num [ add_div ];
          exact le_trans ( Filter.Tendsto.rpow ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ) ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) tendsto_const_nhds ( Or.inl <| by norm_num ) ) ( by norm_num );
        aesop;
      exact ⟨ _, h_ratPowSeq_bounded.abs.eventually ( ge_mem_nhds <| show |1| < 2 by norm_num ) ⟩;
    exact ⟨ h_ratPowSeq_bounded.choose, by filter_upwards [ h_ratPowSeq_bounded.choose_spec, Filter.eventually_gt_atTop 0 ] with n hn hn'; simpa [ hpval_zero ] using hn.trans ( le_mul_of_one_le_right ( by linarith [ abs_nonneg ( ratPowSeq α n ) ] ) ( one_le_zpow₀ ( by norm_cast ) ( by linarith ) ) ) ⟩

end QPCF