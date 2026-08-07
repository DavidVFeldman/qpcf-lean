import Mathlib
import RequestProject.QPCF.Section7Unconditional

/-!
# Example 1.2 / 2.7: the real continued fraction of `xₙ = cos(1/n)`

The paper's Example 1.2 records the first partial quotients of `xₙ = cos(1/n)`:

* `PQ₀(xₙ) = 0` (since `xₙ ∈ (0,1)` for large `n`);
* `PQ₁(xₙ) = 1` for all sufficiently large `n`;
* `PQ₂(xₙ) = 2n² − 1` for all sufficiently large `n`.

(The paper further notes `PQ₃` is a quasi-polynomial of period `6`; we do not compute it
here.)  These are honest real-continued-fraction computations, verified `sorry`-free.  As a
byproduct, `PQ₂(cos(1/n)) → ∞`, giving another concrete unbounded partial-quotient column,
in the spirit of the Section 7 collective-unboundedness phenomenon.

The real Gauss iteration `realGaussIter` and real partial quotients `realPQ` are those of
`FormalStabilityI.lean`; `realGaussIter (m+1) x = (Int.fract (realGaussIter m x))⁻¹`.
-/

namespace QPCF

open Filter Topology Real

/-- The sequence `xₙ = cos(1/n)`. -/
noncomputable def cosSeq (n : ℕ) : ℝ := Real.cos (1 / (n : ℝ))

/-
For `n ≥ 1`, `cos(1/n) ∈ (1/2, 1)`.
-/
theorem cosSeq_mem_Ioo {n : ℕ} (hn : 1 ≤ n) : 1 / 2 < cosSeq n ∧ cosSeq n < 1 := by
  constructor <;> norm_num [ cosSeq ];
  · exact Real.cos_pi_div_three.symm ▸ Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] );
  · nlinarith [ Real.sin_sq_add_cos_sq ( n : ℝ ) ⁻¹, Real.sin_pos_of_pos_of_lt_pi ( inv_pos.mpr ( by positivity : 0 < ( n : ℝ ) ) ) ( by linarith [ Real.pi_gt_three, inv_le_one_of_one_le₀ ( by norm_cast : ( 1 : ℝ ) ≤ n ) ] ) ]

/-
`PQ₀(cos(1/n)) = 0` for `n ≥ 1` (the value lies in `(0,1)`).
-/
theorem realPQ_zero_cos {n : ℕ} (hn : 1 ≤ n) : realPQ 0 (cosSeq n) = 0 := by
  unfold realPQ realGaussIter;
  convert Int.cast_zero;
  exact Int.floor_eq_zero_iff.mpr ⟨ by have := cosSeq_mem_Ioo hn; norm_num at *; linarith, by have := cosSeq_mem_Ioo hn; norm_num at *; linarith ⟩

/-
The first real Gauss iterate of `cos(1/n)` is `1/cos(1/n)` (for `n ≥ 1`).
-/
theorem realGaussIter_one_cos {n : ℕ} (hn : 1 ≤ n) :
    realGaussIter 1 (cosSeq n) = (cosSeq n)⁻¹ := by
  rw [ realGaussIter_succ_fract, Int.fract ];
  norm_num [ realGaussIter_zero, show ⌊cosSeq n⌋ = 0 from Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ show 0 ≤ cosSeq n from Real.cos_nonneg_of_mem_Icc ⟨ by rw [ le_div_iff₀ ( by positivity ) ] ; nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast ], by rw [ div_le_iff₀ ( by positivity ) ] ; nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast ] ⟩ ], by norm_num; linarith [ show cosSeq n < 1 from by linarith [ show cosSeq n < 1 from by linarith [ cosSeq_mem_Ioo hn ] ] ] ⟩ ]

/-
`PQ₁(cos(1/n)) = 1` for all `n ≥ 1`.
-/
theorem realPQ_one_cos {n : ℕ} (hn : 1 ≤ n) : realPQ 1 (cosSeq n) = 1 := by
  norm_num [ realPQ, realGaussIter_one_cos hn ];
  norm_num [ Int.floor_eq_iff ];
  exact ⟨ by rw [ le_inv_comm₀ ] <;> norm_num <;> linarith [ cosSeq_mem_Ioo hn ], by rw [ inv_lt_comm₀ ] <;> norm_num <;> linarith [ cosSeq_mem_Ioo hn ] ⟩

/-
The second real Gauss iterate of `cos(1/n)` is `cos(1/n)/(1 − cos(1/n))` (for `n ≥ 1`).
-/
theorem realGaussIter_two_cos {n : ℕ} (hn : 1 ≤ n) :
    realGaussIter 2 (cosSeq n) = cosSeq n / (1 - cosSeq n) := by
  rw [ show realGaussIter 2 ( cosSeq n ) = ( Int.fract ( realGaussIter 1 ( cosSeq n ) ) ) ⁻¹ from ?_ ];
  · rw [ realGaussIter_one_cos hn, Int.fract ];
    rw [ show ⌊ ( cosSeq n ) ⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ cosSeq_mem_Ioo hn, mul_inv_cancel₀ ( show ( cosSeq n ) ≠ 0 by linarith [ cosSeq_mem_Ioo hn ] ) ], by norm_num; nlinarith [ cosSeq_mem_Ioo hn, mul_inv_cancel₀ ( show ( cosSeq n ) ≠ 0 by linarith [ cosSeq_mem_Ioo hn ] ) ] ⟩ ] ; norm_num ; ring;
    rw [ inv_eq_iff_eq_inv ] ; norm_num ; ring;
    rw [ mul_inv_cancel₀ ( ne_of_gt ( show 0 < cosSeq n from by have := cosSeq_mem_Ioo hn; exact this.1.trans_le' <| by norm_num ) ) ];
  · convert realGaussIter_succ_fract 1 ( cosSeq n ) using 1

/-
Analytic core: eventually `2n² − 1 ≤ cos(1/n)/(1 − cos(1/n)) < 2n²`.
Uses `Real.cos_bound` (`|cos x − (1 − x²/2)| ≤ (5/96)|x|⁴`).
-/
theorem cos_gauss_two_bounds :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) ^ 2 - 1 ≤ cosSeq n / (1 - cosSeq n)
        ∧ cosSeq n / (1 - cosSeq n) < 2 * (n : ℝ) ^ 2) := by
  -- Let's choose any $n \geq 2$.
  have h_n_ge_2 : ∀ n : ℕ, 2 ≤ n → 2 * (n : ℝ) ^ 2 - 1 ≤ cosSeq n / (1 - cosSeq n) ∧ cosSeq n / (1 - cosSeq n) < 2 * (n : ℝ) ^ 2 := by
    intro n hn
    set u : ℝ := 1 / (n : ℝ)
    have hu : 0 < u := by
      positivity
    have hu2 : u ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le zero_lt_two <| mod_cast hn
    have hcos : 1 / 2 < Real.cos u ∧ Real.cos u < 1 := by
      exact ⟨ by rw [ ← Real.cos_pi_div_three ] ; exact Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by linarith [ Real.pi_gt_three ] ), by rw [ ← Real.cos_zero ] ; exact Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by linarith [ Real.pi_gt_three ] ) ⟩
    have hcos_bound : Real.cos u ≥ 1 - u^2 / 2 ∧ Real.cos u ≤ 1 - u^2 / 2 + (5 / 96) * u^4 := by
      constructor;
      · exact Real.one_sub_sq_div_two_le_cos
      · have := @Real.cos_bound u;
        rw [ abs_of_nonneg hu.le ] at this ; linarith [ abs_le.mp ( this ( by linarith ) ) ];
    rw [ le_div_iff₀, div_lt_iff₀ ] <;> norm_num [ cosSeq ] at *;
    · simp +zetaDelta at *;
      constructor <;> nlinarith [ show ( n : ℝ ) ^ 2 ≥ 4 by norm_cast; nlinarith, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ^ 2 ≠ 0 ), inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ^ 4 ≠ 0 ), pow_pos ( by positivity : 0 < ( n : ℝ ) ) 3, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 4 ];
    · grind +revert;
    · grind +revert;
  exact Filter.eventually_atTop.mpr ⟨ 2, h_n_ge_2 ⟩

/-
**`PQ₂(cos(1/n)) = 2n² − 1` for all sufficiently large `n`** (Example 1.2).
-/
theorem realPQ_two_cos_eq :
    ∀ᶠ n : ℕ in atTop, realPQ 2 (cosSeq n) = (2 * (n : ℝ) ^ 2 - 1 : ℝ) := by
  filter_upwards [ cos_gauss_two_bounds, Filter.eventually_ge_atTop 1 ] with n hn hn';
  rw [ realPQ, realGaussIter_two_cos hn' ];
  exact_mod_cast Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩

/-
The second partial quotient of `cos(1/n)` diverges: `|PQ₂(cos(1/n))| → ∞`.
-/
theorem realPQ_two_cos_tendsto_atTop :
    Tendsto (fun n => |realPQ 2 (cosSeq n)|) atTop atTop := by
  rw [ Filter.tendsto_atTop_atTop ];
  intro b
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ a ≥ i, 2 * (a : ℝ) ^ 2 - 1 ≥ b := by
    exact ⟨ ⌈b⌉₊ + 1, fun n hn => by nlinarith [ Nat.le_ceil b, show ( n : ℝ ) ≥ ⌈b⌉₊ + 1 by exact_mod_cast hn ] ⟩;
  obtain ⟨ j, hj ⟩ := Filter.eventually_atTop.mp ( realPQ_two_cos_eq );
  exact ⟨ Max.max i j, fun n hn => by rw [ hj n ( le_trans ( le_max_right _ _ ) hn ) ] ; exact le_trans ( hi n ( le_trans ( le_max_left _ _ ) hn ) ) ( le_abs_self _ ) ⟩

end QPCF