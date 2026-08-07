import Mathlib
import RequestProject.QPCF.Section7Quadrant
import RequestProject.QPCF.Section7Unconditional
import RequestProject.QPCF.BinomialGoverns

/-!
# An unconditional column of collective unboundedness for `aₙ = ((n+1)/n)^α`

`RequestProject.QPCF.Section7Quadrant` states the paper's Theorem 7.1 in "doubly infinite
quadrant" form; the concrete family `aₙ = ((n+1)/n)^α` version there still rests on the
per-pole-depth real-stability input `hstab`.

This file discharges, **unconditionally and `sorry`-free**, the *simplest* pole depth, thereby
showing the collective-unboundedness phenomenon genuinely occurs for `((n+1)/n)^α` and that the
residual hypothesis is not vacuous.  Concretely:

* for `α > 0`, `aₙ = (1+1/n)^α ∈ (1, 2)` for large `n` and `aₙ - 1 → 0⁺`, so the first real
  complete quotient `1/(aₙ - 1) → +∞` and hence `PQ₁(aₙ) → ∞`;
* for `α < 0`, `aₙ ∈ (0, 1)` with `aₙ → 1⁻`, so `1/aₙ → 1⁺` (giving `PQ₁ = 1`), and the second
  complete quotient `aₙ/(1 - aₙ) → +∞`, hence `PQ₂(aₙ) → ∞`.

In either case some fixed column `d ∈ {1, 2}` of the partial-quotient table diverges as
`n → ∞`, so that column is unbounded over **every** infinite set of rows.  This is a genuine
(if modest) unconditional instance of Theorem 7.1's conclusion: at least one depth at which the
family has collectively unbounded partial quotients.
-/

namespace QPCF

open Filter Topology

/-- `aₙ = ((n+1)/n)^α → 1` as `n → ∞`. -/
theorem ratPowSeq_tendsto_one (α : ℚ) :
    Tendsto (ratPowSeq α) atTop (nhds 1) := by
  -- Show that $(n+1)/n$ tends to $1$ as $n$ tends to infinity.
  have h_frac : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
    norm_num [ add_div ];
    exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ) ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) ( by norm_num );
  simpa using h_frac.rpow_const ( Or.inl <| by norm_num )

/-- For `n ≥ 1`, `aₙ = ((n+1)/n)^α > 1` when `α > 0`. -/
theorem one_lt_ratPowSeq (α : ℚ) (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 < ratPowSeq α n := by
  exact Real.one_lt_rpow ( by rw [ lt_div_iff₀ ] <;> norm_cast ; linarith ) ( by positivity )

/-- For `n ≥ 1`, `0 < aₙ = ((n+1)/n)^α < 1` when `α < 0`. -/
theorem ratPowSeq_lt_one (α : ℚ) (hα : α < 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < ratPowSeq α n ∧ ratPowSeq α n < 1 := by
  unfold QPCF.ratPowSeq;
  exact ⟨ by positivity, by simpa using Real.rpow_lt_rpow_of_exponent_lt ( by rw [ lt_div_iff₀ ] <;> norm_cast ; linarith ) ( show ( α : ℝ ) < 0 by exact_mod_cast hα ) ⟩

/-
**First-depth divergence (`α > 0`).**  For `α > 0` the first real partial quotient of
`aₙ = ((n+1)/n)^α` diverges: `|PQ₁(aₙ)| → ∞`.
-/
theorem realPQ_one_ratPow_tendsto_atTop (α : ℚ) (hα : 0 < α) :
    Tendsto (fun n => |realPQ 1 (ratPowSeq α n)|) atTop atTop := by
  -- By definition of `realGaussIter`, we have `realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹`.
  have h_gauss_iter : ∀ n ≥ 1, realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹ := by
    -- By definition of `realGaussIter`, we have `realGaussIter (0 + 1) x = (Int.fract (realGaussIter 0 x))⁻¹`.
    intro n hn
    apply QPCF.realGaussIter_succ_fract 0 (ratPowSeq α n) |> Eq.trans <| by simp [QPCF.realGaussIter_zero];
  -- Since $a_n \to 1$, we have $\text{Int.fract}(a_n) \to 0$.
  have h_fract_zero : Filter.Tendsto (fun n => Int.fract (ratPowSeq α n)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    have h_fract_zero : Filter.Tendsto (fun n => ratPowSeq α n - 1) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [ tendsto_nhdsWithin_iff ];
      exact ⟨ by simpa using QPCF.ratPowSeq_tendsto_one α |> Filter.Tendsto.sub_const <| 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => by simpa using QPCF.one_lt_ratPowSeq α hα hn ⟩ ⟩;
    have h_fract_eq : ∀ᶠ n in Filter.atTop, Int.fract (ratPowSeq α n) = ratPowSeq α n - 1 := by
      have h_eventually : ∀ᶠ n in Filter.atTop, 1 ≤ ratPowSeq α n ∧ ratPowSeq α n < 2 := by
        have h_eventually : ∀ᶠ n in Filter.atTop, 1 < ratPowSeq α n ∧ ratPowSeq α n < 2 := by
          have h_eventually : ∀ᶠ n in Filter.atTop, 1 < ratPowSeq α n := by
            exact Filter.eventually_atTop.mpr ⟨ 1, fun n hn => one_lt_ratPowSeq α hα hn ⟩;
          exact h_eventually.and ( QPCF.ratPowSeq_tendsto_one α |> fun h => h.eventually ( gt_mem_nhds <| by norm_num ) );
        exact h_eventually.mono fun n hn => ⟨ hn.1.le, hn.2 ⟩
      filter_upwards [ h_eventually ] with n hn using by norm_num [ show ⌊ratPowSeq α n⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩, Int.fract ] ;
    rwa [ Filter.tendsto_congr' h_fract_eq ];
  -- Therefore, $\text{realGaussIter 1 (ratPowSeq α n)} \to \infty$.
  have h_gauss_iter_inf : Filter.Tendsto (fun n => realGaussIter 1 (ratPowSeq α n)) Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn; aesop ) ( Filter.Tendsto.inv_tendsto_nhdsGT_zero h_fract_zero );
  convert QPCF.tendsto_abs_floor_atTop _;
  exact Filter.tendsto_abs_atTop_atTop.comp h_gauss_iter_inf

/-
**Second-depth divergence (`α < 0`).**  For `α < 0` the second real partial quotient of
`aₙ = ((n+1)/n)^α` diverges: `|PQ₂(aₙ)| → ∞`.
-/
theorem realPQ_two_ratPow_tendsto_atTop (α : ℚ) (hα : α < 0) :
    Tendsto (fun n => |realPQ 2 (ratPowSeq α n)|) atTop atTop := by
  -- By definition of $ratPowSeq$, we know that $0 < ratPowSeq α n < 1$ for all $n \geq 1$.
  have h_ratPowSeq_bounds : ∀ n ≥ 1, 0 < ratPowSeq α n ∧ ratPowSeq α n < 1 := by
    intros n hn
    apply QPCF.ratPowSeq_lt_one α hα hn;
  -- From `h_ratPowSeq_bounds`, we get `realGaussIter 2 (ratPowSeq α n) = ((ratPowSeq α n)⁻¹ - 1)⁻¹` eventually.
  have h_realGaussIter2 : ∀ᶠ n in Filter.atTop, realGaussIter 2 (ratPowSeq α n) = ((ratPowSeq α n)⁻¹ - 1)⁻¹ := by
    -- By definition of `realGaussIter`, we have `realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹`.
    have h_realGaussIter1 : ∀ n ≥ 1, realGaussIter 1 (ratPowSeq α n) = (ratPowSeq α n)⁻¹ := by
      intro n hn; rw [ QPCF.realGaussIter_succ_fract ] ; norm_num [ Int.fract_eq_iff, h_ratPowSeq_bounds n hn ] ;
      linarith [ h_ratPowSeq_bounds n hn ];
    have h_realGaussIter2 : ∀ᶠ n in atTop, 1 ≤ (ratPowSeq α n)⁻¹ ∧ (ratPowSeq α n)⁻¹ < 2 := by
      have h_inv : Filter.Tendsto (fun n => (ratPowSeq α n)⁻¹) Filter.atTop (nhds 1) := by
        convert Filter.Tendsto.inv₀ ( QPCF.ratPowSeq_tendsto_one α ) _ using 1 <;> norm_num;
      filter_upwards [ h_inv.eventually ( gt_mem_nhds <| show 1 < 2 by norm_num ), Filter.eventually_ge_atTop 1 ] with n hn hn' using ⟨ by nlinarith [ h_ratPowSeq_bounds n hn', inv_mul_cancel₀ ( ne_of_gt <| h_ratPowSeq_bounds n hn' |>.1 ) ], hn ⟩;
    filter_upwards [ h_realGaussIter2, Filter.eventually_ge_atTop 1 ] with n hn hn';
    convert realGaussIter_succ_fract 1 ( ratPowSeq α n ) using 1;
    rw [ h_realGaussIter1 n hn', Int.fract ];
    norm_num [ show ⌊ ( ratPowSeq α n ) ⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩ ];
  -- From `h_ratPowSeq_bounds`, we get `((ratPowSeq α n)⁻¹ - 1)⁻¹ → ∞`.
  have h_inv_tendsto : Filter.Tendsto (fun n => ((ratPowSeq α n)⁻¹ - 1)⁻¹) Filter.atTop Filter.atTop := by
    refine' Filter.Tendsto.inv_tendsto_nhdsGT_zero _;
    rw [ tendsto_nhdsWithin_iff ];
    exact ⟨ by simpa using Filter.Tendsto.sub_const ( Filter.Tendsto.inv₀ ( QPCF.ratPowSeq_tendsto_one α ) ( by norm_num ) ) 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => by simpa using inv_strictAnti₀ ( h_ratPowSeq_bounds n hn |>.1 ) ( h_ratPowSeq_bounds n hn |>.2 ) ⟩ ⟩;
  -- From `h_realGaussIter2` and `h_inv_tendsto`, we get `realGaussIter 2 (ratPowSeq α n) → ∞`.
  have h_realGaussIter2_tendsto : Filter.Tendsto (fun n => realGaussIter 2 (ratPowSeq α n)) Filter.atTop Filter.atTop := by
    rwa [ Filter.tendsto_congr' h_realGaussIter2 ];
  exact QPCF.tendsto_abs_floor_atTop ( tendsto_abs_atTop_atTop.comp h_realGaussIter2_tendsto )

/-- **Unconditional column of collective unboundedness.**  For any non-integer rational `α`
(`hα : α.den ≠ 1`, hence `α ≠ 0`) there is a fixed depth `d ∈ {1, 2}` at which the real
partial quotient of `aₙ = ((n+1)/n)^α` diverges as `n → ∞`. -/
theorem exists_depth_ratPow_tendsto_atTop (α : ℚ) (hα : α.den ≠ 1) :
    ∃ d : ℕ, Tendsto (fun n => |realPQ d (ratPowSeq α n)|) atTop atTop := by
  have hα0 : α ≠ 0 := by
    rintro rfl; simp at hα
  rcases lt_or_gt_of_ne hα0 with h | h
  · exact ⟨2, realPQ_two_ratPow_tendsto_atTop α h⟩
  · exact ⟨1, realPQ_one_ratPow_tendsto_atTop α h⟩

/-- **Unconditional instance of collective unboundedness at one depth.**  For any non-integer
rational `α` there is a depth `d` such that, for **every** infinite set of rows `S ⊆ ℕ`, the
partial quotients `{PQ_d(aₙ) : n ∈ S}` are unbounded.  This is a fully unconditional,
`sorry`-free special case of Theorem 7.1's conclusion for `aₙ = ((n+1)/n)^α`. -/
theorem exists_depth_ratPow_unbounded_on_infinite (α : ℚ) (hα : α.den ≠ 1)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ d : ℕ, ∀ M : ℝ, ∃ n ∈ S, M < |realPQ d (ratPowSeq α n)| := by
  obtain ⟨d, hd⟩ := exists_depth_ratPow_tendsto_atTop α hα
  refine ⟨d, fun M => ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ d (ratPowSeq α n)| :=
    hd.eventually (eventually_gt_atTop M)
  obtain ⟨n, hnS, hMn⟩ := ((frequently_atTop_of_infinite hS).and_eventually hev).exists
  exact ⟨n, hnS, hMn⟩

end QPCF