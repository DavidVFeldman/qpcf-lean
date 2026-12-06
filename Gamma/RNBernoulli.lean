import Gamma.RNExpansion

/-! # The coefficients of the expansion of `R_N` are Bernoulli numbers

`rnCoeff (k + 2) = (k + 1) B_k / 2` for every `k`, with Mathlib's `bernoulli`
(`B_1 = -1/2`) (`rnCoeff_bernoulli`).  Hence `ℓ_{2j+2} = (2j+1) B_{2j} / 2`
(`rnCoeff_even`), `ℓ_3 = -1/2`, and `ℓ_{2j+3} = 0` for `j ≥ 1` (`rnCoeff_odd_zero`);
the Bernoulli series governs `R_N` (`rnTail_governed_bernoulli`).

Method.  The recursion defining `rnCoeff` determines the coefficients uniquely, so it
suffices that the Bernoulli values satisfy the defining equation at every order:
the coefficient of `t^n` in `∑_{k<n} c_k (Tᵏ - Sᵏ) - S³` vanishes (`cB_key`).  With
`[t^{i+1+d}] S^{i+1} = (-1)^d C(i+d, d)` (`Sl_pow_succ_coeff`) this reduces to
`∑_{i ≤ m} C(m+1, i) B'_i = m + 1` (Mathlib's `sum_bernoulli'`).  No
Euler–Maclaurin formula is used.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries BigOperators

set_option autoImplicit false

/-- `[tʲ] (1+t)^{-(k+1)} = (-1)ʲ C(k+j, j)`. -/
theorem uSer_pow_succ_coeff (k j : ℕ) :
    PowerSeries.coeff j (uSer ^ (k + 1)) = (-1 : ℚ) ^ j * (Nat.choose (k + j) j : ℚ) := by
  induction k generalizing j with
  | zero => simp [uSer]
  | succ k ih =>
    have hrec : uSer ^ (k + 1 + 1) * (1 + PowerSeries.X) = uSer ^ (k + 1) := by
      rw [pow_succ, mul_assoc, uSer_mul, mul_one]
    have key : ∀ j : ℕ, PowerSeries.coeff (j + 1) (uSer ^ (k + 1 + 1)) +
        PowerSeries.coeff j (uSer ^ (k + 1 + 1)) =
          PowerSeries.coeff (j + 1) (uSer ^ (k + 1)) := by
      intro j
      rw [← hrec, mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X]
    induction j with
    | zero =>
      rw [(uSer_pow_coeff (k + 1 + 1)).1]
      simp
    | succ j ihj =>
      have h := key j
      rw [ihj, ih (j + 1)] at h
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
      rw [show k + (j + 1) = k + 1 + j by omega] at h
      rw [pow_succ] at h ⊢
      linear_combination h

/-- `[t^{i+1+d}] S^{i+1} = (-1)^d C(i+d, d)`. -/
theorem Sl_pow_succ_coeff (i d : ℕ) :
    (Sl ^ (i + 1)).coeff (((i + 1 + d : ℕ)) : ℤ) = (-1 : ℚ) ^ d * (Nat.choose (i + d) d : ℚ) := by
  rw [Sl_eq, ← map_pow, PowerSeries.coeff_coe, if_neg (by omega), mul_pow,
    show (((i + 1 + d : ℕ)) : ℤ).natAbs = i + 1 + d from rfl,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left,
    uSer_pow_succ_coeff]

/-- The Bernoulli coefficients: `c₀ = c₁ = 0`, `c_{i+2} = (i+1) B_i / 2`. -/
noncomputable def cB : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | (i + 2) => ((i : ℚ) + 1) * bernoulli i / 2

theorem coeff_finsetSum (s : Finset ℕ) (f : ℕ → ℚ⸨X⸩) (j : ℤ) :
    (∑ k ∈ s, f k).coeff j = ∑ k ∈ s, (f k).coeff j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

/-- **The Bernoulli values solve the defining equation at every order.** -/
theorem cB_key (n : ℕ) :
    (∑ k ∈ Finset.range n, single 0 (cB k) * (Tl ^ k - Sl ^ k) - Sl ^ 3).coeff (n : ℤ) = 0 := by
  rw [coeff_sub, coeff_finsetSum]
  have hterm : ∀ k ∈ Finset.range n, (single 0 (cB k) * (Tl ^ k - Sl ^ k)).coeff (n : ℤ) =
      -(cB k * (Sl ^ k).coeff (n : ℤ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [single_zero_mul_coeff, coeff_sub, Tl_pow_coeff, if_neg (by omega)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  have h0 : cB 0 = 0 := rfl
  have h1 : cB 1 = 0 := rfl
  rcases n with _ | _ | _ | m
  · rw [Sl_pow_coeff 3 _ (by omega)]
    simp
  · rw [Sl_pow_coeff 3 _ (by omega)]
    simp [h0]
  · rw [Sl_pow_coeff 3 _ (by omega)]
    simp [Finset.sum_range_succ, h0, h1]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [h0, h1, zero_add, zero_mul, add_zero]
    have hterm2 : ∀ i ∈ Finset.range (m + 1),
        cB (i + 1 + 1) * (Sl ^ (i + 1 + 1)).coeff (((m + 1 + 1 + 1 : ℕ)) : ℤ) =
          (-1 : ℚ) ^ (m + 1) * ((((m + 2 : ℕ)) : ℚ) / 2) *
            ((Nat.choose (m + 1) i : ℚ) * bernoulli' i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hi)
      have hc := Sl_pow_succ_coeff (i + 1) (d + 1)
      rw [show i + d + 1 + 1 + 1 = i + 1 + 1 + (d + 1) by omega, hc]
      have hcB : cB (i + 1 + 1) = ((i : ℚ) + 1) * bernoulli i / 2 := rfl
      have hb : bernoulli i = (-1 : ℚ) ^ i * bernoulli' i := rfl
      rw [hcB, hb]
      have hsucc : (i + d + 1 + 1) * Nat.choose (i + d + 1) i =
          Nat.choose (i + d + 1 + 1) (i + 1) * (i + 1) := Nat.succ_mul_choose_eq (i + d + 1) i
      have hn : (i + 1) * Nat.choose (i + 1 + (d + 1)) (d + 1) =
          (i + d + 2) * Nat.choose (i + d + 1) i := by
        rw [← Nat.choose_symm_add, show i + 1 + (d + 1) = i + d + 1 + 1 by omega,
          show i + d + 2 = i + d + 1 + 1 by omega, hsucc]
        ring
      have hq : ((i : ℚ) + 1) * (Nat.choose (i + 1 + (d + 1)) (d + 1) : ℚ) =
          (((i + d + 2 : ℕ)) : ℚ) * (Nat.choose (i + d + 1) i : ℚ) := by
        exact_mod_cast hn
      linear_combination ((-1 : ℚ) ^ i * (-1) ^ (d + 1) * bernoulli' i / 2) * hq
    have h3 : (Sl ^ 3).coeff (((m + 1 + 1 + 1 : ℕ)) : ℤ) =
        (-1 : ℚ) ^ m * (((m : ℚ) + 2) * ((m : ℚ) + 1) / 2) := by
      rw [show m + 1 + 1 + 1 = 2 + 1 + m by omega]
      have h : (Sl ^ 3).coeff (((2 + 1 + m : ℕ)) : ℤ) =
          (-1 : ℚ) ^ m * (Nat.choose (2 + m) m : ℚ) := Sl_pow_succ_coeff 2 m
      rw [h, ← Nat.choose_symm_add, Nat.cast_choose_two]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, sum_bernoulli', h3]
    push_cast
    ring

/-- **The recursion's coefficients are the Bernoulli coefficients.** -/
theorem rnCoeff_eq_cB (m : ℕ) : rnCoeff m = cB m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · rfl
  · have hE : (rnStep m).1 =
        ∑ k ∈ Finset.range (m + 1), single 0 (cB k) * (Tl ^ k - Sl ^ k) - Sl ^ 3 := by
      rw [rnStep_fst_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_range.mp hk)]
    have hkey := cB_key (m + 1 + 1)
    rw [Finset.sum_range_succ, add_sub_right_comm, coeff_add, ← hE, single_zero_mul_coeff,
      diff_coeff (m + 1) _ (by omega), if_pos (by omega)] at hkey
    have hidx : (((m + 1 + 1 : ℕ)) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    rw [hidx] at hkey
    push_cast at hkey
    show -((rnStep m).1.coeff ((m : ℤ) + 2)) / ((m : ℚ) + 1) = cB (m + 1)
    rw [div_eq_iff (by positivity)]
    linear_combination (-1 : ℚ) * hkey

/-- **`ℓ_{k+2} = (k+1) B_k / 2`.** -/
theorem rnCoeff_bernoulli (k : ℕ) : rnCoeff (k + 2) = ((k : ℚ) + 1) * bernoulli k / 2 := by
  rw [rnCoeff_eq_cB]
  rfl

/-- **`ℓ_{2j+2} = (2j+1) B_{2j} / 2`.** -/
theorem rnCoeff_even (j : ℕ) :
    rnCoeff (2 * j + 2) = (2 * (j : ℚ) + 1) * bernoulli (2 * j) / 2 := by
  rw [rnCoeff_bernoulli]
  push_cast
  ring

/-- **`ℓ_{2j+3} = 0` for `j ≥ 1`.** -/
theorem rnCoeff_odd_zero (j : ℕ) (hj : 1 ≤ j) : rnCoeff (2 * j + 3) = 0 := by
  rw [show 2 * j + 3 = (2 * j + 1) + 2 by ring, rnCoeff_bernoulli]
  have h : bernoulli' (2 * j + 1) = 0 := bernoulli'_odd_eq_zero ⟨j, rfl⟩ (by omega)
  rw [show bernoulli (2 * j + 1) = (-1 : ℚ) ^ (2 * j + 1) * bernoulli' (2 * j + 1) from rfl, h]
  ring

/-- **The Bernoulli series governs `R_N`.** -/
theorem rnTail_governed_bernoulli :
    Governs (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk cB)) rnTail := by
  have h : rnSeries = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk cB) := by
    rw [rnSeries]
    congr 2
    funext m
    exact rnCoeff_eq_cB m
  rw [← h]
  exact rnTail_governed

end QPCF
