import Forward.Sweep3

/-!
# Verification sweep, part 4

The sign-sensitive `R_N` model floors, with the fifth/sixth coefficient hypotheses
that are necessary at the reciprocal integer boundary.
-/

namespace QPCF

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter Topology HahnSeries
open scoped LaurentSeries BigOperators

/-
In the boundary case `c₅=0`, positivity of `1/2+4c₆` makes the reciprocal
error eventually negative.
-/
theorem rnReciprocalError_eventually_neg_of_c5_zero
    {c6 : ℝ} (hc6 : 0 < 1 / 2 + 4 * c6) :
    ∀ᶠ n : ℕ in atTop, rnReciprocalError 0 c6 n < 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n > 0 ∧ |(n : ℝ)^2 * rnReciprocalError 0 c6 n - (-(1 / 2 + 4 * c6))| < (1 / 2 + 4 * c6) / 2 := by
    have := rnReciprocalError_second_coefficient c6;
    exact Filter.eventually_atTop.mp ( this.eventually ( Metric.ball_mem_nhds _ <| half_pos hc6 ) ) |> fun ⟨ N, hN ⟩ ↦ ⟨ N + 1, fun n hn ↦ ⟨ by linarith, hN n <| by linarith ⟩ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop N ] with n hn using by nlinarith [ abs_lt.mp ( hN n hn |>.2 ), show ( n : ℝ ) ^ 2 > 0 by exact sq_pos_of_pos ( Nat.cast_pos.mpr ( hN n hn |>.1 ) ) ] ;

/-
The reciprocal error tends to zero under either sign hypothesis relevant to the
first floor.
-/
theorem rnReciprocalError_tendsto_zero {c5 c6 : ℝ} :
    Tendsto (rnReciprocalError c5 c6) atTop (𝓝 0) := by
  convert Tendsto.div_atTop ( rnReciprocalError_first_coefficient c5 c6 ) ( tendsto_natCast_atTop_atTop ) using 0;
  exact Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ mul_div_cancel_left₀ _ ( by positivity ) ] )

/-
Under the corrected sign hypothesis, the first partial quotient of the six-term
model is eventually `2n²+2n`.
-/
theorem rnSixTermModel_realPQ_one {c5 c6 : ℝ}
    (hsign : 0 < c5 ∨ (c5 = 0 ∧ 0 < 1 / 2 + 4 * c6)) :
    ∀ᶠ n : ℕ in atTop,
      realPQ 1 (rnSixTermModel c5 c6 n) =
        (2 * (n : ℝ)^2 + 2 * n : ℝ) := by
  -- To prove the limit, we use the definition of `rnSixTermModel` and `rnReciprocalError`.
  have h_limit : ∀ᶠ n in atTop, rnSixTermModel c5 c6 n ∈ Set.Ioo (0 : ℝ) 1 := by
    refine' Filter.eventually_atTop.mpr ⟨ 4 * ⌈|c5| + |c6| + 1⌉₊ + 1, fun n hn => ⟨ _, _ ⟩ ⟩;
    · unfold rnSixTermModel;
      split_ifs <;> norm_num at *;
      · linarith;
      · field_simp;
        cases abs_cases c5 <;> cases abs_cases c6 <;> nlinarith [ Nat.le_ceil ( |c5| + |c6| + 1 ), show ( n : ℝ ) ≥ 4 * ⌈|c5| + |c6| + 1⌉₊ + 1 by exact_mod_cast hn, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 2, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 3, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 4 ];
    · unfold rnSixTermModel;
      split_ifs <;> norm_num;
      field_simp;
      cases abs_cases c5 <;> cases abs_cases c6 <;> nlinarith [ Nat.le_ceil ( |c5| + |c6| + 1 ), show ( n : ℝ ) ≥ 4 * ⌈|c5| + |c6| + 1⌉₊ + 1 by exact_mod_cast hn, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 2, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 3, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 4, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 5 ];
  have h_limit : ∀ᶠ n in atTop, rnReciprocalError c5 c6 n < 0 := by
    cases hsign <;> simp_all +decide [ rnReciprocalError_eventually_neg_of_c5_pos, rnReciprocalError_eventually_neg_of_c5_zero ];
    · exact Filter.eventually_atTop.mp ( rnReciprocalError_eventually_neg_of_c5_pos ‹_› );
    · exact Filter.eventually_atTop.mp ( rnReciprocalError_eventually_neg_of_c5_zero ( by linarith ) );
  have h_limit : ∀ᶠ n in atTop, rnReciprocalError c5 c6 n > -1 / 2 := by
    have := QPCF.rnReciprocalError_tendsto_zero ( c5 := c5 ) ( c6 := c6 ) ; exact this.eventually ( lt_mem_nhds <| show ( -1 / 2 : ℝ ) < 0 by norm_num ) ;
  filter_upwards [ ‹∀ᶠ n in atTop, rnSixTermModel c5 c6 n ∈ Set.Ioo ( 0 : ℝ ) 1›, ‹∀ᶠ n in atTop, rnReciprocalError c5 c6 n < 0›, ‹∀ᶠ n in atTop, rnReciprocalError c5 c6 n > -1 / 2›, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' hn''' ; simp_all +decide [ realPQ, realGaussIter_succ_fract ];
  unfold rnReciprocalError at *;
  norm_num [ Int.fract, show ⌊rnSixTermModel c5 c6 n⌋ = 0 from Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩ ] at *;
  exact_mod_cast Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩

/-
Under the same corrected sign hypothesis, the second partial quotient is
eventually one.
-/
theorem rnSixTermModel_realPQ_two {c5 c6 : ℝ}
    (hsign : 0 < c5 ∨ (c5 = 0 ∧ 0 < 1 / 2 + 4 * c6)) :
    ∀ᶠ n : ℕ in atTop,
      realPQ 2 (rnSixTermModel c5 c6 n) = 1 := by
  -- By definition of `rnSixTermModel`, we know that for large enough `n`, the value of the model is within `(0, 1)`.
  have h_model_range : ∀ᶠ n : ℕ in atTop, 0 < rnSixTermModel c5 c6 n ∧ rnSixTermModel c5 c6 n < 1 := by
    have h_model_range : Filter.Tendsto (rnSixTermModel c5 c6) Filter.atTop (nhds 0) := by
      unfold rnSixTermModel;
      rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ] ; norm_num;
      exact le_trans ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.sub ( tendsto_inv_atTop_zero.comp ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) |> Filter.Tendsto.mul_const _ ) ( tendsto_inv_atTop_zero.comp ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) |> Filter.Tendsto.mul_const _ ) ) ( tendsto_inv_atTop_zero.comp ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) |> Filter.Tendsto.mul_const _ ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( by norm_num );
    have h_model_pos : ∀ᶠ n in Filter.atTop, 0 < rnSixTermModel c5 c6 n := by
      have h_model_pos : Filter.Tendsto (fun n : ℕ => (rnSixTermModel c5 c6 n) / (1 / (2 * (n : ℝ)^2))) Filter.atTop (nhds 1) := by
        unfold rnSixTermModel;
        rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ];
        -- Simplify the expression inside the limit.
        suffices h_simplify : Filter.Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ) + 1 / (2 * (n : ℝ)^2) + 2 * c5 / (n : ℝ)^3 + 2 * c6 / (n : ℝ)^4)) Filter.atTop (nhds 1) by
          refine h_simplify.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ eq_div_iff ( by positivity ) ] ; ring );
        exact le_trans ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.div_atTop ( Filter.Tendsto.const_mul_atTop zero_lt_two ( Filter.tendsto_pow_atTop ( by norm_num ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) ) ) ) ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( by norm_num ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) ) ) ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( by norm_num ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) ) ) ( by norm_num );
      filter_upwards [ h_model_pos.eventually ( lt_mem_nhds zero_lt_one ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by exact lt_of_not_ge fun h => hn.not_ge <| div_nonpos_of_nonpos_of_nonneg h <| by positivity;
    exact h_model_pos.and ( h_model_range.eventually ( gt_mem_nhds zero_lt_one ) );
  -- By definition of `realGaussIter`, we know that for large enough `n`, the first complete quotient is `B + 1 + ε`, where `ε` is the reciprocal error term.
  have h_first_complete_quotient : ∀ᶠ n : ℕ in atTop, realGaussIter 1 (rnSixTermModel c5 c6 n) = (2 * (n : ℝ)^2 + 2 * n) + 1 + rnReciprocalError c5 c6 n := by
    have h_first_complete_quotient : ∀ᶠ n : ℕ in atTop, realGaussIter 1 (rnSixTermModel c5 c6 n) = (rnSixTermModel c5 c6 n)⁻¹ := by
      filter_upwards [ h_model_range ] with n hn;
      rw [ realGaussIter_succ_fract ];
      norm_num [ hn.1.le, hn.2 ];
    filter_upwards [ h_first_complete_quotient, h_model_range ] with n hn hn' using by rw [ hn, rnReciprocalError ] ; ring;
  -- By definition of `rnReciprocalError`, we know that for large enough `n`, the value of the reciprocal error term is within `(-1/2, 0)`.
  have h_reciprocal_error_range : ∀ᶠ n : ℕ in atTop, -1 / 2 < rnReciprocalError c5 c6 n ∧ rnReciprocalError c5 c6 n < 0 := by
    have h_reciprocal_error_range : ∀ᶠ n : ℕ in atTop, rnReciprocalError c5 c6 n < 0 := by
      cases hsign <;> simp_all +decide [ rnReciprocalError_eventually_neg_of_c5_pos, rnReciprocalError_eventually_neg_of_c5_zero ];
      · exact Filter.eventually_atTop.mp ( rnReciprocalError_eventually_neg_of_c5_pos ‹_› );
      · exact Filter.eventually_atTop.mp ( rnReciprocalError_eventually_neg_of_c5_zero ( by linarith ) );
    have h_reciprocal_error_range : Filter.Tendsto (fun n : ℕ => (n : ℝ) * rnReciprocalError c5 c6 n) Filter.atTop (nhds (-4 * c5)) := by
      apply rnReciprocalError_first_coefficient;
    have := h_reciprocal_error_range.eventually ( Metric.ball_mem_nhds _ <| show ( 0 : ℝ ) < 1 / 2 by norm_num );
    filter_upwards [ this, ‹∀ᶠ n : ℕ in atTop, rnReciprocalError c5 c6 n < 0›, Filter.eventually_gt_atTop ⌈2 * |4 * c5|⌉₊ ] with n hn hn' hn'' ; constructor <;> cases abs_cases ( 4 * c5 ) <;> nlinarith [ Nat.le_ceil ( 2 * |4 * c5| ), show ( n : ℝ ) ≥ ⌈2 * |4 * c5|⌉₊ + 1 by exact_mod_cast hn'', abs_lt.mp hn ] ;
  filter_upwards [ h_model_range, h_first_complete_quotient, h_reciprocal_error_range ] with n hn hn' hn'';
  unfold realPQ;
  rw [ show realGaussIter 2 ( rnSixTermModel c5 c6 n ) = 1 / ( 1 + rnReciprocalError c5 c6 n ) from ?_ ];
  · norm_num [ show ⌊ ( 1 + rnReciprocalError c5 c6 n ) ⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ mul_inv_cancel₀ ( by linarith : ( 1 + rnReciprocalError c5 c6 n ) ≠ 0 ) ], by norm_num; nlinarith [ mul_inv_cancel₀ ( by linarith : ( 1 + rnReciprocalError c5 c6 n ) ≠ 0 ) ] ⟩ ];
  · rw [ realGaussIter_succ_fract ];
    norm_num [ hn', Int.fract_eq_iff ];
    exact ⟨ by linarith, hn''.2, ⟨ 2 * n ^ 2 + 2 * n, by push_cast; ring ⟩ ⟩

end QPCF

#print axioms QPCF.rnSixTermModel_realPQ_one
#print axioms QPCF.rnSixTermModel_realPQ_two