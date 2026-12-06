import Gamma.Cantor
import RequestProject.QPCF.ConverseAnalytic

/-! # The asymptotic expansion of the tail `R_N = ∑_{m > N} m⁻³`

`rnTail N = ∑_{m > N} m⁻³` is governed (`Governs`) by the series
`rnSeries = ∑ₖ rnCoeff k · tᵏ`, whose coefficients are fixed by the telescoping
equation `Φ(t) - Φ(t/(1+t)) = (t/(1+t))³` (`rnTail_governed`).  The first coefficients
are `0, 0, 1/2, -1/2, 1/4, 0, -1/12, 0, 1/12, 0, -3/20, 0` (`rnCoeff_values`).

Method.  With `T = t` (governing `n⁻¹`) and `S = t/(1+t)` (governing `(n+1)⁻¹`), the
coefficient of `t^j` in `Tᵏ - Sᵏ` vanishes for `j ≤ k` and equals `k` for `j = k + 1`.
So coefficients can be chosen one at a time to make
`E_m = ∑_{k ≤ m} c_k (Tᵏ - Sᵏ) - S³` vanish through order `m + 1`.  `E_m` governs
`D_m(n) = Φ_m(n) - Φ_m(n+1) - (n+1)⁻³` for `Φ_m(n) = ∑_{k ≤ m} c_k n⁻ᵏ`, so
`D_m(n) = O(n^{-(m+2)})`, and summing the telescoping identity over `n ≥ N` gives
`R_N - Φ_m(N) = O(N^{-(m+1)})`.  The numerical values come from an explicit
eleven-term `Φ` whose `D(n)` is an explicit rational function of order 13.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- `R_N = ∑_{m > N} m⁻³`. -/
noncomputable def rnTail (N : ℕ) : ℝ := ∑' m : ℕ, (((m + (N + 1) : ℕ) : ℝ) ^ 3)⁻¹

/-! ## Power-series facts -/

/-- `u = 1/(1+t)`. -/
noncomputable def uSer : PowerSeries ℚ := PowerSeries.mk fun n => (-1 : ℚ) ^ n

theorem uSer_mul : uSer * (1 + PowerSeries.X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  rcases n with _ | n
  · simp [uSer]
  · rw [PowerSeries.coeff_succ_mul_X]
    simp [uSer, pow_succ]

theorem coeff_zero_mul' (f g : PowerSeries ℚ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul]
  simp

theorem coeff_one_mul' (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul]
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide)]

theorem uSer_pow_coeff (k : ℕ) :
    PowerSeries.coeff 0 (uSer ^ k) = 1 ∧ PowerSeries.coeff 1 (uSer ^ k) = -(k : ℚ) := by
  have h0 : PowerSeries.coeff 0 uSer = 1 := by simp [uSer]
  have h1 : PowerSeries.coeff 1 uSer = -1 := by simp [uSer]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    constructor
    · rw [coeff_zero_mul', ih.1, h0, mul_one]
    · rw [coeff_one_mul', ih.1, ih.2, h0, h1]
      push_cast
      ring

/-! ## The series `T` and `S` -/

/-- `T = t`. -/
noncomputable def Tl : ℚ⸨X⸩ := single 1 1

/-- `U = 1/(1+t)`. -/
noncomputable def Ul : ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ uSer

/-- `S = t/(1+t)`. -/
noncomputable def Sl : ℚ⸨X⸩ := Tl * Ul

theorem Sl_eq : Sl = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * uSer) := by
  rw [map_mul, HahnSeries.ofPowerSeries_X]
  rfl

theorem Ul_mul : Ul * (1 + Tl) = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) uSer_mul
  rw [map_mul, map_add, map_one, map_one, HahnSeries.ofPowerSeries_X] at h
  exact h

theorem Tl_pow_coeff (k : ℕ) (j : ℤ) : (Tl ^ k).coeff j = if j = k then 1 else 0 := by
  rw [Tl, single_pow, coeff_single]
  simp

theorem Sl_pow_coeff (k : ℕ) (j : ℤ) (hj : j ≤ (k : ℤ) + 1) :
    (Sl ^ k).coeff j = if j = k then 1 else if j = (k : ℤ) + 1 then -(k : ℚ) else 0 := by
  rw [Sl_eq, ← map_pow, PowerSeries.coeff_coe, mul_pow, PowerSeries.coeff_X_pow_mul']
  obtain ⟨h0, h1⟩ := uSer_pow_coeff k
  by_cases hneg : j < 0
  · rw [if_pos hneg, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hneg]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ j)
    simp only [Int.natAbs_ofNat]
    by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      have : m = k ∨ m = k + 1 := by omega
      rcases this with rfl | rfl
      · simp [h0]
      · rw [show k + 1 - k = 1 by omega, h1]
        simp
    · rw [if_neg hkm, if_neg (by omega), if_neg (by omega)]

/-- The coefficients of `Tᵏ - Sᵏ` through order `k + 1`. -/
theorem diff_coeff (k : ℕ) (j : ℤ) (hj : j ≤ (k : ℤ) + 1) :
    (Tl ^ k - Sl ^ k).coeff j = if j = (k : ℤ) + 1 then (k : ℚ) else 0 := by
  rw [coeff_sub, Tl_pow_coeff, Sl_pow_coeff k j hj]
  by_cases h1 : j = k
  · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j = (k : ℤ) + 1
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]; ring

theorem single_zero_mul_coeff (c : ℚ) (x : ℚ⸨X⸩) (j : ℤ) :
    (single 0 c * x).coeff j = c * x.coeff j := by
  have h := coeff_single_mul_add (r := c) (x := x) (a := j) (b := (0 : ℤ))
  rw [add_zero] at h
  exact h

/-! ## The coefficients -/

/-- The successive remainders `E_m` and coefficients `c_m`. -/
noncomputable def rnStep : ℕ → ℚ⸨X⸩ × ℚ
  | 0 => (-(Sl ^ 3), 0)
  | m + 1 =>
    ((rnStep m).1 + single 0 (-((rnStep m).1.coeff ((m : ℤ) + 2)) / ((m : ℚ) + 1)) *
        (Tl ^ (m + 1) - Sl ^ (m + 1)),
      -((rnStep m).1.coeff ((m : ℤ) + 2)) / ((m : ℚ) + 1))

/-- The coefficient of `tᵐ` in the expansion of `R_N`. -/
noncomputable def rnCoeff (m : ℕ) : ℚ := (rnStep m).2

/-- The governing series of `R_N`. -/
noncomputable def rnSeries : ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk rnCoeff)

theorem rnCoeff_zero : rnCoeff 0 = 0 := rfl

theorem rnStep_fst_eq (m : ℕ) :
    (rnStep m).1 = ∑ k ∈ Finset.range (m + 1), single 0 (rnCoeff k) * (Tl ^ k - Sl ^ k) -
      Sl ^ 3 := by
  induction m with
  | zero => simp [rnStep, rnCoeff]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    show (rnStep m).1 + single 0 (rnCoeff (m + 1)) * (Tl ^ (m + 1) - Sl ^ (m + 1)) = _
    rw [ih]
    ring

theorem rnStep_coeff (m : ℕ) (j : ℤ) (hj : j ≤ (m : ℤ) + 1) : (rnStep m).1.coeff j = 0 := by
  induction m generalizing j with
  | zero =>
    show (-(Sl ^ 3)).coeff j = 0
    rw [coeff_neg, Sl_pow_coeff 3 j (by omega), if_neg (by omega), if_neg (by omega), neg_zero]
  | succ m ih =>
    show ((rnStep m).1 + single 0 (-((rnStep m).1.coeff ((m : ℤ) + 2)) / ((m : ℚ) + 1)) *
        (Tl ^ (m + 1) - Sl ^ (m + 1))).coeff j = 0
    rw [coeff_add, single_zero_mul_coeff, diff_coeff (m + 1) j (by push_cast; omega)]
    by_cases hjm : j ≤ (m : ℤ) + 1
    · rw [ih j hjm, if_neg (by push_cast; omega)]; ring
    · have hj2 : j = (m : ℤ) + 2 := by push_cast at hj; omega
      rw [if_pos (by push_cast; omega), hj2]
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-! ## Governance of the pieces -/

theorem governs_const (c : ℚ) : Governs (single 0 c) (fun _ => (c : ℝ)) := by
  have h := monomial_governs 0 c
  simpa using h

theorem governs_pow {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) (k : ℕ) :
    Governs (f ^ k) (fun n => (a n) ^ k) := by
  induction k with
  | zero => simpa using Governs.one
  | succ k ih =>
    have := Governs.mul ih h
    simpa [pow_succ] using this

theorem governs_sub {f g : ℚ⸨X⸩} {a b : ℕ → ℝ} (hf : Governs f a) (hg : Governs g b) :
    Governs (f - g) (fun n => a n - b n) := by
  simpa [sub_eq_add_neg] using Governs.add hf (Governs.neg hg)

theorem governs_sum (s : Finset ℕ) (f : ℕ → ℚ⸨X⸩) (g : ℕ → ℕ → ℝ)
    (h : ∀ k ∈ s, Governs (f k) (g k)) :
    Governs (∑ k ∈ s, f k) (fun n => ∑ k ∈ s, g k n) := by
  induction s using Finset.induction_on with
  | empty => simpa using Governs.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have := Governs.add h1 h2
    simpa [Finset.sum_insert ha] using this

theorem governs_Tl : Governs Tl (fun n => ((n : ℝ))⁻¹) := by
  have h := Governs.inv (monomial_governs 1 1)
    (single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0))
  have hinv : (single (-((1 : ℕ) : ℤ)) (1 : ℚ))⁻¹ = Tl := by
    apply inv_eq_of_mul_eq_one_right
    rw [Tl, single_mul_single]
    simp
  rw [hinv] at h
  have e : (fun n : ℕ => ((n : ℝ))⁻¹) = (fun n : ℕ => (((1 : ℚ) : ℝ) * (n : ℝ) ^ 1)⁻¹) := by
    funext n; simp
  rw [e]
  exact h

theorem governs_Sl : Governs Sl (fun n => ((n : ℝ) + 1)⁻¹) := by
  have hprod : (single (-((1 : ℕ) : ℤ)) (1 : ℚ) + 1) * Sl = 1 := by
    have h1 : single (-((1 : ℕ) : ℤ)) (1 : ℚ) * Tl = 1 := by
      rw [Tl, single_mul_single]; simp
    calc (single (-((1 : ℕ) : ℤ)) (1 : ℚ) + 1) * Sl
        = (single (-((1 : ℕ) : ℤ)) (1 : ℚ) * Tl + Tl) * Ul := by rw [Sl]; ring
      _ = (1 + Tl) * Ul := by rw [h1]
      _ = 1 := by rw [mul_comm]; exact Ul_mul
  have hne : (single (-((1 : ℕ) : ℤ)) (1 : ℚ) + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have h := Governs.inv (Governs.add (monomial_governs 1 1) Governs.one) hne
  rw [inv_eq_of_mul_eq_one_right hprod] at h
  have e : (fun n : ℕ => ((n : ℝ) + 1)⁻¹) =
      (fun n : ℕ => (((1 : ℚ) : ℝ) * (n : ℝ) ^ 1 + 1)⁻¹) := by
    funext n; simp
  rw [e]
  exact h

/-! ## The telescoping estimate -/

/-- Partial sum `Φ_m(n) = ∑_{k ≤ m} c_k n⁻ᵏ` for a coefficient sequence `c`. -/
noncomputable def phiSum (c : ℕ → ℚ) (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (c k : ℝ) * ((n : ℝ)⁻¹) ^ k

theorem summable_rn (N : ℕ) : Summable (fun m : ℕ => (((m + (N + 1) : ℕ) : ℝ) ^ 3)⁻¹) :=
  (summable_nat_add_iff (N + 1)).mpr
    (Real.summable_nat_pow_inv.mpr (by norm_num) : Summable fun n : ℕ => ((n : ℝ) ^ 3)⁻¹)

theorem inv_pow_le_tele (K : ℕ) {N n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) :
    ((n : ℝ)⁻¹) ^ (K + 2) ≤ ((N : ℝ)⁻¹) ^ K * (2 * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : ((n : ℝ)⁻¹) ^ K ≤ ((N : ℝ)⁻¹) ^ K :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hn') K
  have h2 : ((n : ℝ)⁻¹) ^ 2 ≤ 2 * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := by
    rw [inv_sub_inv (by positivity) (by positivity)]
    rw [div_eq_mul_inv, inv_pow]
    have : ((n : ℝ) ^ 2)⁻¹ ≤ 2 * ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  calc ((n : ℝ)⁻¹) ^ (K + 2) = ((n : ℝ)⁻¹) ^ K * ((n : ℝ)⁻¹) ^ 2 := by rw [pow_add]
    _ ≤ ((N : ℝ)⁻¹) ^ K * (2 * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Telescoping.**  If `Φ → 0` and `Φ(n) - Φ(n+1) - (n+1)⁻³ = O(n^{-(K+2)})`, then
`R_N - Φ(N) = O(N^{-(K+1)})`. -/
theorem tail_approx (Φ : ℕ → ℝ) (hΦ : Tendsto Φ atTop (𝓝 0)) (K : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (n0 : ℕ) (hD : ∀ n, n0 ≤ n → 1 ≤ n →
      |Φ n - Φ (n + 1) - (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹| ≤ C * ((n : ℝ)⁻¹) ^ (K + 2)) :
    ∀ N, n0 ≤ N → 1 ≤ N → |rnTail N - Φ N| ≤ 2 * C * ((N : ℝ)⁻¹) ^ (K + 1) := by
  intro N hN0 hN1
  set d : ℕ → ℝ := fun i => (((i + (N + 1) : ℕ) : ℝ) ^ 3)⁻¹ with hd
  set Dv : ℕ → ℝ := fun n => Φ n - Φ (n + 1) - (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ with hDv
  have hpartial : ∀ L : ℕ, ∑ i ∈ Finset.range L, d i =
      Φ N - Φ (N + L) - ∑ i ∈ Finset.range L, Dv (N + i) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [hd, hDv]
      rw [show L + (N + 1) = N + L + 1 by omega, show N + (L + 1) = N + L + 1 by omega]
      ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have htele : ∀ L : ℕ, ∑ i ∈ Finset.range L,
      (((N + i : ℕ) : ℝ)⁻¹ - (((N + i : ℕ) : ℝ) + 1)⁻¹) ≤ (N : ℝ)⁻¹ := by
    intro L
    have heq : ∑ i ∈ Finset.range L, (((N + i : ℕ) : ℝ)⁻¹ - (((N + i : ℕ) : ℝ) + 1)⁻¹) =
        (N : ℝ)⁻¹ - (((N + L : ℕ) : ℝ))⁻¹ := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [heq]
    have : (0 : ℝ) ≤ (((N + L : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  have hbound : ∀ L : ℕ, |∑ i ∈ Finset.range L, Dv (N + i)| ≤ 2 * C * ((N : ℝ)⁻¹) ^ (K + 1) := by
    intro L
    calc |∑ i ∈ Finset.range L, Dv (N + i)|
        ≤ ∑ i ∈ Finset.range L, |Dv (N + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range L, C * (((N : ℝ)⁻¹) ^ K *
            (2 * (((N + i : ℕ) : ℝ)⁻¹ - (((N + i : ℕ) : ℝ) + 1)⁻¹))) := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (hD (N + i) (by omega) (by omega)) ?_
          exact mul_le_mul_of_nonneg_left (inv_pow_le_tele K hN1 (by omega)) hC
      _ = 2 * C * ((N : ℝ)⁻¹) ^ K * ∑ i ∈ Finset.range L,
            (((N + i : ℕ) : ℝ)⁻¹ - (((N + i : ℕ) : ℝ) + 1)⁻¹) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ 2 * C * ((N : ℝ)⁻¹) ^ K * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (htele L) (by positivity)
      _ = 2 * C * ((N : ℝ)⁻¹) ^ (K + 1) := by rw [pow_succ]; ring
  have hlim1 : Tendsto (fun L => ∑ i ∈ Finset.range L, d i) atTop (𝓝 (rnTail N)) :=
    (summable_rn N).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun L : ℕ => Φ (N + L)) atTop (𝓝 0) :=
    hΦ.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
      (fun b => ⟨b, by omega⟩))
  have hf : Tendsto (fun L => |∑ i ∈ Finset.range L, d i - Φ N|) atTop
      (𝓝 |rnTail N - Φ N|) :=
    ((hlim1.sub tendsto_const_nhds).abs)
  have hg : Tendsto (fun L : ℕ => |Φ (N + L)| + 2 * C * ((N : ℝ)⁻¹) ^ (K + 1)) atTop
      (𝓝 (|0| + 2 * C * ((N : ℝ)⁻¹) ^ (K + 1))) :=
    (hlim2.abs).add tendsto_const_nhds
  rw [abs_zero, zero_add] at hg
  refine le_of_tendsto_of_tendsto' hf hg (fun L => ?_)
  rw [hpartial L]
  have h3 := hbound L
  calc |Φ N - Φ (N + L) - ∑ i ∈ Finset.range L, Dv (N + i) - Φ N|
      = |-(Φ (N + L)) - ∑ i ∈ Finset.range L, Dv (N + i)| := by ring_nf
    _ ≤ |Φ (N + L)| + |∑ i ∈ Finset.range L, Dv (N + i)| := by
        refine le_trans (abs_sub _ _) ?_
        rw [abs_neg]
    _ ≤ |Φ (N + L)| + 2 * C * ((N : ℝ)⁻¹) ^ (K + 1) := by linarith

/-! ## `pval` of a power series -/

theorem pval_coe_mk (a : ℕ → ℚ) (M : ℕ) (n : ℕ) :
    pval (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk a)) (M : ℤ) n = phiSum a M n := by
  set F := HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk a) with hF
  have hcoeff : ∀ k : ℤ, F.coeff k = if k < 0 then 0 else a k.natAbs := by
    intro k
    rw [hF, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  rw [pval_eq_finset_sum]
  unfold phiSum
  -- reduce both sides to a sum over `Finset.Icc 0 M`
  have hlow : ∀ k ∈ Finset.Icc F.order (M : ℤ), k ∉ Finset.Icc (0 : ℤ) M →
      (F.coeff k : ℝ) * (n : ℝ) ^ (-k) = 0 := by
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    have : k < 0 := by omega
    rw [hcoeff k, if_pos this]; simp
  have hhigh : ∀ k ∈ Finset.Icc (0 : ℤ) M, k ∉ Finset.Icc F.order (M : ℤ) →
      (F.coeff k : ℝ) * (n : ℝ) ^ (-k) = 0 := by
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    have : k < F.order := by omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order this]; simp
  have e1 : ∑ k ∈ Finset.Icc F.order (M : ℤ), (F.coeff k : ℝ) * (n : ℝ) ^ (-k) =
      ∑ k ∈ Finset.Icc F.order (M : ℤ) ∪ Finset.Icc 0 (M : ℤ),
        (F.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k hk hk'
    rcases Finset.mem_union.mp hk with h | h
    · exact absurd h hk'
    · exact hhigh k h hk'
  have e2 : ∑ k ∈ Finset.Icc (0 : ℤ) M, (F.coeff k : ℝ) * (n : ℝ) ^ (-k) =
      ∑ k ∈ Finset.Icc F.order (M : ℤ) ∪ Finset.Icc 0 (M : ℤ),
        (F.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro k hk hk'
    rcases Finset.mem_union.mp hk with h | h
    · exact hlow k h hk'
    · exact absurd h hk'
  rw [e1, ← e2]
  refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun i : ℕ => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc, Finset.coe_range, Set.mem_Iio] at hk ⊢
    omega
  · intro i hi
    simp only [Finset.coe_Icc, Set.mem_Icc, Finset.coe_range, Set.mem_Iio] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    simp only
    omega
  · intro i _
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
    rw [hcoeff, if_neg (by omega)]
    simp [zpow_neg, zpow_natCast, inv_pow]

theorem tendsto_phiSum (c : ℕ → ℚ) (hc : c 0 = 0) (m : ℕ) :
    Tendsto (fun n => phiSum c m n) atTop (𝓝 0) := by
  unfold phiSum
  have : (0 : ℝ) = ∑ k ∈ Finset.range (m + 1), (0 : ℝ) := by simp
  rw [this]
  apply tendsto_finset_sum
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hc]
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := (h1.pow k).const_mul (c k : ℝ)
    rw [zero_pow (by omega), mul_zero] at h2
    exact h2

/-! ## Governance of `R_N` -/

theorem rn_D_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n → 1 ≤ n →
    |phiSum rnCoeff m n - phiSum rnCoeff m (n + 1) - (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹| ≤
      C * ((n : ℝ)⁻¹) ^ (m + 2) := by
  -- the governing series of `D_m`
  have hG1 : Governs (∑ k ∈ Finset.range (m + 1), single 0 (rnCoeff k) * Tl ^ k)
      (fun n => ∑ k ∈ Finset.range (m + 1), (rnCoeff k : ℝ) * ((n : ℝ)⁻¹) ^ k) :=
    governs_sum _ _ _ (fun k _ => Governs.mul (governs_const _) (governs_pow governs_Tl k))
  have hG2 : Governs (∑ k ∈ Finset.range (m + 1), single 0 (rnCoeff k) * Sl ^ k)
      (fun n => ∑ k ∈ Finset.range (m + 1), (rnCoeff k : ℝ) * (((n : ℝ) + 1)⁻¹) ^ k) :=
    governs_sum _ _ _ (fun k _ => Governs.mul (governs_const _) (governs_pow governs_Sl k))
  have hG3 : Governs (Sl ^ 3) (fun n => (((n : ℝ) + 1)⁻¹) ^ 3) := governs_pow governs_Sl 3
  have hE := governs_sub (governs_sub hG1 hG2) hG3
  have hEeq : (∑ k ∈ Finset.range (m + 1), single 0 (rnCoeff k) * Tl ^ k -
      ∑ k ∈ Finset.range (m + 1), single 0 (rnCoeff k) * Sl ^ k) - Sl ^ 3 = (rnStep m).1 := by
    rw [rnStep_fst_eq, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hEeq] at hE
  obtain ⟨C, hC⟩ := hE ((m : ℤ) + 1)
  have hpv : ∀ n, pval (rnStep m).1 ((m : ℤ) + 1) n = 0 := by
    intro n
    unfold pval
    apply finsum_eq_zero_of_forall_eq_zero
    intro k
    apply finsum_eq_zero_of_forall_eq_zero
    intro hk
    rw [rnStep_coeff m k hk]
    simp
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hC
  refine ⟨max C 0, le_max_right _ _, n0, fun n hn hn1 => ?_⟩
  have h := hn0 n hn
  rw [hpv, sub_zero] at h
  have hpow : (n : ℝ) ^ (-((m : ℤ) + 1 + 1)) = ((n : ℝ)⁻¹) ^ (m + 2) := by
    rw [show -((m : ℤ) + 1 + 1) = -(((m + 2 : ℕ)) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, inv_pow]
  rw [hpow] at h
  have hval : phiSum rnCoeff m n - phiSum rnCoeff m (n + 1) - (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ =
      (∑ k ∈ Finset.range (m + 1), (rnCoeff k : ℝ) * ((n : ℝ)⁻¹) ^ k -
        ∑ k ∈ Finset.range (m + 1), (rnCoeff k : ℝ) * (((n : ℝ) + 1)⁻¹) ^ k) -
        (((n : ℝ) + 1)⁻¹) ^ 3 := by
    unfold phiSum
    push_cast
    rw [inv_pow]
  rw [hval]
  refine le_trans h ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **`R_N` is governed by `rnSeries`.** -/
theorem rnTail_governed : Governs rnSeries rnTail := by
  -- orders `m ≥ 0`
  have hnat : ∀ m : ℕ, BigOpow (fun n => rnTail n - pval rnSeries (m : ℤ) n) (-((m : ℤ) + 1)) := by
    intro m
    obtain ⟨C, hC, n0, hD⟩ := rn_D_bound m
    have h := tail_approx (phiSum rnCoeff m) (tendsto_phiSum rnCoeff rnCoeff_zero m) m C hC n0 hD
    refine ⟨2 * C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max n0 1)] with N hN
    rw [rnSeries, pval_coe_mk]
    have h2 := h N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)
    have hpow : (N : ℝ) ^ (-((m : ℤ) + 1)) = ((N : ℝ)⁻¹) ^ (m + 1) := by
      rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, inv_pow]
    rw [hpow]
    exact h2
  intro M
  rcases le_or_lt 0 M with hM | hM
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM
    exact hnat m
  · -- negative orders: `pval rnSeries M = 0`, and `R_N = O(N⁻¹)`
    have hzero : ∀ n, pval rnSeries M n = 0 := by
      intro n
      unfold pval
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      apply finsum_eq_zero_of_forall_eq_zero
      intro hk
      rw [rnSeries, PowerSeries.coeff_coe, if_pos (by omega)]
      simp
    have h0 := hnat 0
    have hp0 : ∀ n, pval rnSeries ((0 : ℕ) : ℤ) n = 0 := by
      intro n
      rw [rnSeries, pval_coe_mk]
      simp [phiSum, rnCoeff_zero]
    simp only [hp0, sub_zero] at h0
    simp only [hzero, sub_zero]
    exact BigOpow.mono h0 (by push_cast; omega)

/-! ## The first coefficients -/

/-- The explicit coefficients through order 11. -/
def rnP (k : ℕ) : ℚ :=
  if k = 2 then 1 / 2 else if k = 3 then -1 / 2 else if k = 4 then 1 / 4 else
  if k = 6 then -1 / 12 else if k = 8 then 1 / 12 else if k = 10 then -3 / 20 else 0

theorem rnP_phi (n : ℕ) : phiSum rnP 11 n =
    1 / 2 * ((n : ℝ)⁻¹) ^ 2 - 1 / 2 * ((n : ℝ)⁻¹) ^ 3 + 1 / 4 * ((n : ℝ)⁻¹) ^ 4 -
      1 / 12 * ((n : ℝ)⁻¹) ^ 6 + 1 / 12 * ((n : ℝ)⁻¹) ^ 8 - 3 / 20 * ((n : ℝ)⁻¹) ^ 10 := by
  simp [phiSum, rnP, Finset.sum_range_succ]
  ring

theorem rnP_D_bound (n : ℕ) (hn : 1 ≤ n) :
    |phiSum rnP 11 n - phiSum rnP 11 (n + 1) - (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹| ≤
      105 * ((n : ℝ)⁻¹) ^ (11 + 2) := by
  rw [rnP_phi, rnP_phi]
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) with hxdef
  have hcast : ((n + 1 : ℕ) : ℝ) = x + 1 := by push_cast; rfl
  rw [hcast]
  have hxpos : 0 < x := by linarith
  set P : ℝ := 300 * x ^ 7 + 1050 * x ^ 6 + 1718 * x ^ 5 + 1670 * x ^ 4 + 1030 * x ^ 3 +
    400 * x ^ 2 + 90 * x + 9 with hP
  have hid : 1 / 2 * (x⁻¹) ^ 2 - 1 / 2 * (x⁻¹) ^ 3 + 1 / 4 * (x⁻¹) ^ 4 -
      1 / 12 * (x⁻¹) ^ 6 + 1 / 12 * (x⁻¹) ^ 8 - 3 / 20 * (x⁻¹) ^ 10 -
      (1 / 2 * ((x + 1)⁻¹) ^ 2 - 1 / 2 * ((x + 1)⁻¹) ^ 3 + 1 / 4 * ((x + 1)⁻¹) ^ 4 -
      1 / 12 * ((x + 1)⁻¹) ^ 6 + 1 / 12 * ((x + 1)⁻¹) ^ 8 - 3 / 20 * ((x + 1)⁻¹) ^ 10) -
      ((x + 1) ^ 3)⁻¹ = -P / (60 * x ^ 10 * (x + 1) ^ 10) := by
    rw [hP]
    field_simp
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < P),
    abs_of_pos (by positivity : (0 : ℝ) < 60 * x ^ 10 * (x + 1) ^ 10)]
  have hPle : P ≤ 6267 * x ^ 7 := by
    have h1 : x ^ 6 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    have h2 : x ^ 5 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    have h3 : x ^ 4 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    have h4 : x ^ 3 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : x ^ 2 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    have h6 : x ≤ x ^ 7 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 7)
    have h7 : (1 : ℝ) ≤ x ^ 7 := one_le_pow₀ hx
    rw [hP]; linarith
  have hx10 : x ^ 10 ≤ (x + 1) ^ 10 := pow_le_pow_left₀ hxpos.le (by linarith) 10
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc P * x ^ (11 + 2) ≤ 6267 * x ^ 7 * x ^ (11 + 2) :=
        mul_le_mul_of_nonneg_right hPle (by positivity)
    _ = 6267 * (x ^ 10 * x ^ 10) := by ring
    _ ≤ 6267 * (x ^ 10 * (x + 1) ^ 10) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hx10 (by positivity)
    _ ≤ 105 * (60 * x ^ 10 * (x + 1) ^ 10) := by
        have : 0 ≤ x ^ 10 * (x + 1) ^ 10 := by positivity
        nlinarith

/-- **The first coefficients of the expansion of `R_N`.** -/
theorem rnCoeff_eq_rnP (k : ℕ) (hk : k ≤ 11) : rnCoeff k = rnP k := by
  have hA : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ (Set.univ : Set ℕ) →
      |rnTail n - pval rnSeries ((11 : ℕ) : ℤ) n| ≤ C * (n : ℝ) ^ (-(((11 : ℕ) : ℤ) + 1)) := by
    obtain ⟨C, hC⟩ := rnTail_governed ((11 : ℕ) : ℤ)
    exact ⟨C, hC.mono fun n hn _ => hn⟩
  have hB : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ (Set.univ : Set ℕ) →
      |rnTail n - pval (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk rnP)) ((11 : ℕ) : ℤ) n| ≤
        C * (n : ℝ) ^ (-(((11 : ℕ) : ℤ) + 1)) := by
    have h := tail_approx (phiSum rnP 11) (tendsto_phiSum rnP (by simp [rnP]) 11) 11 105
      (by norm_num) 1 (fun n _ hn => rnP_D_bound n hn)
    refine ⟨2 * 105, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN _
    rw [pval_coe_mk]
    have hpow : (N : ℝ) ^ (-(((11 : ℕ) : ℤ) + 1)) = ((N : ℝ)⁻¹) ^ (11 + 1) := by
      rw [show -(((11 : ℕ) : ℤ) + 1) = -(((11 + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, inv_pow]
    rw [hpow]
    exact h N hN hN
  have hS : ∃ᶠ n in atTop, n ∈ (Set.univ : Set ℕ) :=
    Filter.Frequently.of_forall fun _ => Set.mem_univ _
  have h := part3_coeff_eq_of_common_governance rnTail rnSeries
    (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk rnP)) Set.univ hS ((11 : ℕ) : ℤ) hA hB
    (k : ℤ) (by exact_mod_cast hk)
  rw [rnSeries, PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_neg (by omega),
    if_neg (by omega), Int.natAbs_ofNat, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
  exact h

/-- **Values.** -/
theorem rnCoeff_values :
    rnCoeff 0 = 0 ∧ rnCoeff 1 = 0 ∧ rnCoeff 2 = 1 / 2 ∧ rnCoeff 3 = -1 / 2 ∧
      rnCoeff 4 = 1 / 4 ∧ rnCoeff 5 = 0 ∧ rnCoeff 6 = -1 / 12 ∧ rnCoeff 7 = 0 ∧
      rnCoeff 8 = 1 / 12 ∧ rnCoeff 9 = 0 ∧ rnCoeff 10 = -3 / 20 ∧ rnCoeff 11 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [rnCoeff_eq_rnP _ (by norm_num)] <;> simp [rnP] <;> norm_num

end QPCF
