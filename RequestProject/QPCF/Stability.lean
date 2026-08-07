import Mathlib

open scoped BigOperators
open Filter Topology

/-!
# Formal stability: the auxiliary estimates

This file formalizes the two auxiliary lemmas underlying the *formal stability theorem*
of the paper "On some rings of continued fractions with asymptotically polynomial
partial quotients":

* `floor_stability` (Lemma 3.3): if `xₙ = yₙ + O(n^{-N})` and the distance from `yₙ` to
  the integers is `≥ c·n^{-M}` for large `n`, then, provided `N > M`, we have
  `⌊xₙ⌋ = ⌊yₙ⌋` for all large `n`.
* `inversion_stability` (Lemma 3.4): if `xₙ = Aₙ + εₙ` with `|εₙ| ≤ C·n^{-α}` and
  `|Aₙ| ≥ c·n^{-β}`, then `1/xₙ = 1/Aₙ + O(n^{-(α-2β)})`.

The distance from a real `y` to the integers is expressed via `Int.fract y`: the
condition `dist(y, ℤ) ≥ δ` is `δ ≤ Int.fract y ∧ Int.fract y ≤ 1 - δ`.
-/

namespace QPCF

/-
**Lemma 3.3 (Floor stability).**  Let `x`, `y : ℕ → ℝ` with `xₙ = yₙ + O(n^{-N})`
(here `|xₙ - yₙ| ≤ C / n^N`) and suppose the distance from `yₙ` to `ℤ` is at least
`c / n^M` for all large `n`.  If `N > M` then `⌊xₙ⌋ = ⌊yₙ⌋` for all large `n`.
-/
theorem floor_stability (x y : ℕ → ℝ) (N M : ℕ) (c C : ℝ) (hc : 0 < c)
    (hMN : M < N)
    (hclose : ∀ᶠ n : ℕ in atTop, |x n - y n| ≤ C / (n : ℝ) ^ N)
    (hdist : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ Int.fract (y n) ∧ Int.fract (y n) ≤ 1 - c / (n : ℝ) ^ M) :
    ∀ᶠ n : ℕ in atTop, ⌊x n⌋ = ⌊y n⌋ := by
  -- Since $N > M$, we have $C / n^N < c / n^M$ for sufficiently large $n$.
  have h_bound : ∀ᶠ n in Filter.atTop, C / (n ^ N : ℝ) < c / (n ^ M : ℝ) := by
    -- We can divide both sides by $n^M$ to get $C / n^{N-M} < c$.
    have h_div : ∀ᶠ n in Filter.atTop, C / (n ^ (N - M) : ℝ) < c := by
      exact Filter.Tendsto.eventually ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( Nat.sub_ne_zero_of_lt hMN ) ) ) ( gt_mem_nhds hc );
    filter_upwards [ h_div, Filter.eventually_gt_atTop 0 ] with n hn hn';
    convert div_lt_div_iff_of_pos_right ( pow_pos hn' M ) |>.2 hn using 1 ; rw [ div_div, ← pow_add, Nat.sub_add_cancel hMN.le ];
  filter_upwards [ hclose, hdist, h_bound.natCast_atTop ] with n hn hn' hn'' ; rw [ Int.floor_eq_iff ] ; constructor <;> linarith [ abs_le.mp hn, Int.fract_add_floor ( y n ), Int.fract_nonneg ( y n ), Int.fract_lt_one ( y n ), hn'.1, hn'.2, hn'' ] ;

/-
**Lemma 3.4 (Inversion stability).**  Let `x`, `A : ℕ → ℝ` with `Aₙ ≠ 0`,
`|xₙ - Aₙ| ≤ C / n^α` and `|Aₙ| ≥ c / n^β` for large `n`.  Then
`1/xₙ = 1/Aₙ + O(n^{-(α - 2β)})`, i.e. there is a constant `C'` with
`|1/xₙ - 1/Aₙ| ≤ C' · n^{2β - α}` for all large `n`.
-/
theorem inversion_stability (x A : ℕ → ℝ) (α β : ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hne : ∀ᶠ n : ℕ in atTop, A n ≠ 0)
    (hclose : ∀ᶠ n : ℕ in atTop, |x n - A n| ≤ C / (n : ℝ) ^ α)
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ β ≤ |A n|)
    (hαβ : 2 * β < α) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ᶠ n : ℕ in atTop, |1 / x n - 1 / A n| ≤ C' * (n : ℝ) ^ (2 * β - α : ℤ) := by
  -- Set $C' = 2C/c^2$. We have $1/x n - 1/A n = (A n - x n)/(x n * A n)$, so $|1/x n - 1/A n| = |x n - A n| / (|x n| * |A n|)$.
  use 2 * C / c^2
  simp;
  -- For large n: |A n| ≥ c/n^β > 0, and |x n - A n| ≤ C/n^α. Since 2β < α, C/n^α ≤ (c/2)/n^β eventually (because C/n^α = (C/n^(α-β))/n^β and α-β ≥ 1 so C/n^(α-β) → 0 < c/2).
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, |A n| ≥ c / (n : ℝ) ^ β ∧ |x n - A n| ≤ C / (n : ℝ) ^ α ∧ (c / 2) / (n : ℝ) ^ β ≤ |A n| ∧ |x n| ≥ (c / 2) / (n : ℝ) ^ β ∧ n > 0 := by
    -- Since $2β < α$, we have $C/n^α ≤ (c/2)/n^β$ eventually.
    have h_eventually : ∀ᶠ n in atTop, C / (n : ℝ) ^ α ≤ (c / 2) / (n : ℝ) ^ β := by
      -- We can divide both sides by $n^\beta$ to get $C / n^{\alpha - \beta} \leq c / 2$.
      suffices h_div : ∀ᶠ n in atTop, C / (n : ℝ) ^ (α - β) ≤ c / 2 by
        filter_upwards [ h_div, Filter.eventually_gt_atTop 0 ] with n hn hn' ; rw [ show n ^ α = n ^ ( α - β ) * n ^ β by rw [ ← pow_add, Nat.sub_add_cancel ( by linarith ) ] ] ; convert div_le_div_of_nonneg_right hn ( pow_nonneg hn'.le β ) using 1 ; ring;
      exact Filter.Tendsto.eventually ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( Nat.sub_ne_zero_of_lt ( by linarith ) ) ) ) ( ge_mem_nhds ( by positivity ) );
    simp +zetaDelta at *;
    obtain ⟨ N₁, hN₁ ⟩ := hlow; obtain ⟨ N₂, hN₂ ⟩ := hclose; obtain ⟨ N₃, hN₃ ⟩ := h_eventually; use Max.max N₁ ( Max.max N₂ ( Max.max ( Nat.ceil N₃ ) 1 ) ) ; intros n hn; simp_all +decide ;
    grind;
  -- Then |1/x n - 1/A n| = |x n - A n|/(|x n| * |A n|) ≤ (C/n^α)/((c/2)/n^β · c/n^β) = (C/n^α) · (2/(c^2)) · n^(2β) = (2C/c^2) · n^(2β - α).
  have h_bound : ∀ n ≥ N₀, |(x n)⁻¹ - (A n)⁻¹| ≤ (2 * C / c^2) * (n : ℝ) ^ (2 * β - α : ℤ) := by
    intros n hn
    have h_abs : |(x n)⁻¹ - (A n)⁻¹| ≤ |x n - A n| / (|x n| * |A n|) := by
      rw [ inv_sub_inv ];
      · rw [ abs_div, abs_mul, abs_sub_comm ];
      · intro H; specialize hN₀ n hn; simp_all +decide ;
        exact not_le_of_gt ( by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr hN₀.2.2.2.2 ) _ ) ) hN₀.2.2.2.1;
      · intro H; specialize hN₀ n hn; norm_num [ H ] at hN₀; linarith [ show 0 < c / 2 / ( n : ℝ ) ^ β by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr hN₀.2.2.2.2 ) _ ) ] ;
    -- Substitute the bounds into the inequality.
    have h_subst : |(x n)⁻¹ - (A n)⁻¹| ≤ (C / (n : ℝ) ^ α) / ((c / 2 / (n : ℝ) ^ β) * (c / (n : ℝ) ^ β)) := by
      refine le_trans h_abs ?_;
      gcongr <;> nlinarith [ hN₀ n hn, show 0 < c / 2 / ( n : ℝ ) ^ β by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr ( hN₀ n hn |>.2.2.2.2 ) ) _ ), show 0 < c / ( n : ℝ ) ^ β by exact div_pos hc ( pow_pos ( Nat.cast_pos.mpr ( hN₀ n hn |>.2.2.2.2 ) ) _ ) ];
    convert h_subst using 1 ; norm_num [ zpow_sub₀, show n ≠ 0 by linarith [ hN₀ n hn ] ] ; ring;
    norm_cast ; norm_num ; ring;
  exact ⟨ by positivity, N₀, h_bound ⟩

end QPCF