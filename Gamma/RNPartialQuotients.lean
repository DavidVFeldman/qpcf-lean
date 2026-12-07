import Gamma.RNExpansion
import RequestProject.QPCF.FormalStabilityI

/-! # The first four partial quotients of `R_N`

For every `N ≥ 72`,
`PQ₀(R_N) = 0`, `PQ₁(R_N) = 2N² + 2N`, `PQ₂(R_N) = 1`, `PQ₃(R_N) = 6N² + 6N + 7`
(`rnTail_partialQuotients`).

Method.  A real `x` has partial quotients `0, p, 1, q` exactly when it lies strictly
between `[0; p, 1, q+1]` and `[0; p, 1, q]` (`cf_three`, the direction used here).
With `Φ(N)` the eleven-term truncation, `|R_N - Φ(N)| ≤ 210 N⁻¹²` (from
`tail_approx` and `rnP_D_bound`), and the two inequalities
`[0; p, 1, q+1] < Φ(N) - 210 N⁻¹²` and `Φ(N) + 210 N⁻¹² < [0; p, 1, q]` reduce, after
clearing denominators, to the positivity of two explicit polynomials in `N`, which
have only positive coefficients once `N = k + 72` is substituted.
-/

namespace QPCF

open Filter Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem floor_fract_of_bounds {z : ℝ} {k : ℤ} (h1 : (k : ℝ) ≤ z) (h2 : z < k + 1) :
    ⌊z⌋ = k ∧ Int.fract z = z - k := by
  have hf : ⌊z⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  refine ⟨hf, ?_⟩
  show z - ((⌊z⌋ : ℤ) : ℝ) = z - k
  rw [hf]

/-- **Three Gauss steps.**  If `[0; p, 1, q+1] < x < [0; p, 1, q]` with `p, q ≥ 1`, then
the partial quotients of `x` begin `0, p, 1, q`. -/
theorem cf_three (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : ℝ)
    (hA : ((q : ℝ) + 2) / ((p : ℝ) * ((q : ℝ) + 2) + (q : ℝ) + 1) < x)
    (hB : x < ((q : ℝ) + 1) / ((p : ℝ) * ((q : ℝ) + 1) + (q : ℝ))) :
    realPQ 0 x = 0 ∧ realPQ 1 x = p ∧ realPQ 2 x = 1 ∧ realPQ 3 x = q := by
  have hP : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hQ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ0 : (q : ℝ) ≠ 0 := by positivity
  have hQ1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hQ2 : (q : ℝ) + 2 ≠ 0 := by positivity
  have hDA : (p : ℝ) * ((q : ℝ) + 2) + (q : ℝ) + 1 ≠ 0 := by positivity
  have hDB : (p : ℝ) * ((q : ℝ) + 1) + (q : ℝ) ≠ 0 := by positivity
  have hApos : 0 < ((q : ℝ) + 2) / ((p : ℝ) * ((q : ℝ) + 2) + (q : ℝ) + 1) := by positivity
  have hBpos : 0 < ((q : ℝ) + 1) / ((p : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) := by positivity
  have hxpos : 0 < x := hApos.trans hA
  have hB1 : ((q : ℝ) + 1) / ((p : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hx1 : x < 1 := hB.trans hB1
  -- depth 0
  have f0 := floor_fract_of_bounds (z := x) (k := 0) (by simp; linarith) (by simp; linarith)
  have g1 : realGaussIter 1 x = x⁻¹ := by
    show realGaussIter (0 + 1) x = x⁻¹
    rw [realGaussIter_succ_fract, realGaussIter_zero, f0.2]; simp
  -- depth 1
  have hBinv : (((q : ℝ) + 1) / ((p : ℝ) * ((q : ℝ) + 1) + (q : ℝ)))⁻¹ =
      (p : ℝ) + (q : ℝ) / ((q : ℝ) + 1) := by
    rw [inv_div]; field_simp <;> ring
  have hAinv : (((q : ℝ) + 2) / ((p : ℝ) * ((q : ℝ) + 2) + (q : ℝ) + 1))⁻¹ =
      (p : ℝ) + ((q : ℝ) + 1) / ((q : ℝ) + 2) := by
    rw [inv_div]; field_simp <;> ring
  have hz1lo : (p : ℝ) + (q : ℝ) / ((q : ℝ) + 1) < x⁻¹ := by
    rw [← hBinv]; exact (inv_lt_inv₀ hBpos hxpos).mpr hB
  have hz1hi : x⁻¹ < (p : ℝ) + ((q : ℝ) + 1) / ((q : ℝ) + 2) := by
    rw [← hAinv]; exact (inv_lt_inv₀ hxpos hApos).mpr hA
  have hq1 : 0 ≤ (q : ℝ) / ((q : ℝ) + 1) := by positivity
  have hq2 : ((q : ℝ) + 1) / ((q : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have f1 := floor_fract_of_bounds (z := x⁻¹) (k := (p : ℤ))
    (by push_cast; linarith) (by push_cast; linarith)
  have g2 : realGaussIter 2 x = (x⁻¹ - (p : ℝ))⁻¹ := by
    show realGaussIter (1 + 1) x = _
    rw [realGaussIter_succ_fract, g1, f1.2]
    push_cast <;> rfl
  -- depth 2
  have hy1lo : (q : ℝ) / ((q : ℝ) + 1) < x⁻¹ - (p : ℝ) := by linarith
  have hy1hi : x⁻¹ - (p : ℝ) < ((q : ℝ) + 1) / ((q : ℝ) + 2) := by linarith
  have hy1pos : 0 < x⁻¹ - (p : ℝ) := lt_of_lt_of_le' hy1lo hq1
  have hz2lo : ((q : ℝ) + 2) / ((q : ℝ) + 1) < (x⁻¹ - (p : ℝ))⁻¹ := by
    have h := (inv_lt_inv₀ (by positivity) hy1pos).mpr hy1hi
    rwa [inv_div] at h
  have hz2hi : (x⁻¹ - (p : ℝ))⁻¹ < ((q : ℝ) + 1) / (q : ℝ) := by
    have h := (inv_lt_inv₀ hy1pos (by positivity)).mpr hy1lo
    rwa [inv_div] at h
  have he1 : ((q : ℝ) + 2) / ((q : ℝ) + 1) = 1 + 1 / ((q : ℝ) + 1) := by
    field_simp <;> ring
  have he2 : ((q : ℝ) + 1) / (q : ℝ) = 1 + 1 / (q : ℝ) := by
    field_simp <;> ring
  have hinvQ : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hQ
  have hinvQ1 : 0 < 1 / ((q : ℝ) + 1) := by positivity
  have f2 := floor_fract_of_bounds (z := (x⁻¹ - (p : ℝ))⁻¹) (k := 1)
    (by push_cast; linarith) (by push_cast; linarith)
  have g3 : realGaussIter 3 x = ((x⁻¹ - (p : ℝ))⁻¹ - 1)⁻¹ := by
    show realGaussIter (2 + 1) x = _
    rw [realGaussIter_succ_fract, g2, f2.2]
    push_cast <;> rfl
  -- depth 3
  have hy2lo : 1 / ((q : ℝ) + 1) < (x⁻¹ - (p : ℝ))⁻¹ - 1 := by linarith
  have hy2hi : (x⁻¹ - (p : ℝ))⁻¹ - 1 < 1 / (q : ℝ) := by linarith
  have hy2pos : 0 < (x⁻¹ - (p : ℝ))⁻¹ - 1 := hinvQ1.trans hy2lo
  have hz3lo : (q : ℝ) < ((x⁻¹ - (p : ℝ))⁻¹ - 1)⁻¹ := by
    have h := (inv_lt_inv₀ (by positivity) hy2pos).mpr hy2hi
    rwa [one_div, inv_inv] at h
  have hz3hi : ((x⁻¹ - (p : ℝ))⁻¹ - 1)⁻¹ < (q : ℝ) + 1 := by
    have h := (inv_lt_inv₀ hy2pos (by positivity)).mpr hy2lo
    rwa [one_div, inv_inv] at h
  have f3 := floor_fract_of_bounds (z := ((x⁻¹ - (p : ℝ))⁻¹ - 1)⁻¹) (k := (q : ℤ))
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold realPQ; rw [realGaussIter_zero, f0.1]; simp
  · unfold realPQ; rw [g1, f1.1]; simp
  · unfold realPQ; rw [g2, f2.1]; simp
  · unfold realPQ; rw [g3, f3.1]; simp

/-- `|R_N - Φ(N)| ≤ 210 N⁻¹²`, with `Φ` the eleven-term truncation. -/
theorem rnTail_sub_phi (N : ℕ) (hN : 1 ≤ N) :
    |rnTail N - phiSum rnP 11 N| ≤ 210 * ((N : ℝ)⁻¹) ^ 12 := by
  have h := tail_approx (phiSum rnP 11) (tendsto_phiSum rnP (by simp [rnP]) 11) 11 105
    (by norm_num) 1 (fun n _ hn => rnP_D_bound n hn) N hN hN
  have e : (2 : ℝ) * 105 * ((N : ℝ)⁻¹) ^ (11 + 1) = 210 * ((N : ℝ)⁻¹) ^ 12 := by norm_num
  linarith

/-- Upper certificate: `Φ(N) + 210 N⁻¹² < [0; p, 1, q]` for `N ≥ 72`. -/
theorem rn_upper_cert (k : ℕ) (y P Q : ℝ) (hy : y = (k : ℝ) + 72)
    (hP : P = 2 * y ^ 2 + 2 * y) (hQ : Q = 6 * y ^ 2 + 6 * y + 7) :
    (1 / 2 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 3 + 1 / 4 * (y⁻¹) ^ 4 - 1 / 12 * (y⁻¹) ^ 6 +
        1 / 12 * (y⁻¹) ^ 8 - 3 / 20 * (y⁻¹) ^ 10) + 210 * (y⁻¹) ^ 12 <
      (Q + 1) / (P * (Q + 1) + Q) := by
  subst hP hQ
  have hypos : 0 < y := by rw [hy]; positivity
  have hy0 : y ≠ 0 := hypos.ne'
  have hden : 0 < (2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 1) + (6 * y ^ 2 + 6 * y + 7) := by
    positivity
  have hd0 := hden.ne'
  have key : (6 * y ^ 2 + 6 * y + 7 + 1) /
        ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 1) + (6 * y ^ 2 + 6 * y + 7)) -
      ((1 / 2 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 3 + 1 / 4 * (y⁻¹) ^ 4 - 1 / 12 * (y⁻¹) ^ 6 +
        1 / 12 * (y⁻¹) ^ 8 - 3 / 20 * (y⁻¹) ^ 10) + 210 * (y⁻¹) ^ 12) =
      (5 * y ^ 8 - 10 * y ^ 7 - 27 * y ^ 6 + 106 * y ^ 5 - 150929 * y ^ 4 - 302202 * y ^ 3 -
        428337 * y ^ 2 - 277200 * y - 88200) / (60 * y ^ 12 *
        ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 1) + (6 * y ^ 2 + 6 * y + 7))) := by
    field_simp
    ring
  have hnum : 0 < 5 * y ^ 8 - 10 * y ^ 7 - 27 * y ^ 6 + 106 * y ^ 5 - 150929 * y ^ 4 - 302202 * y ^ 3 -
        428337 * y ^ 2 - 277200 * y - 88200 := by
    have e : 5 * y ^ 8 - 10 * y ^ 7 - 27 * y ^ 6 + 106 * y ^ 5 - 150929 * y ^ 4 - 302202 * y ^ 3 -
        428337 * y ^ 2 - 277200 * y - 88200 =
        5 * (k : ℝ) ^ 8 + 2870 * (k : ℝ) ^ 7 + 720693 * (k : ℝ) ^ 6 + 103409242 * (k : ℝ) ^ 5 +
          9273000511 * (k : ℝ) ^ 4 + 532131258726 * (k : ℝ) ^ 3 +
          19082388559455 * (k : ℝ) ^ 2 + 390943224200736 * (k : ℝ) + 3502987091843256 := by
      rw [hy]; ring
    rw [e]; positivity
  have hpos := div_pos hnum (by positivity : (0 : ℝ) < 60 * y ^ 12 *
    ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 1) + (6 * y ^ 2 + 6 * y + 7)))
  rw [← key] at hpos
  linarith

/-- Lower certificate: `[0; p, 1, q+1] < Φ(N) - 210 N⁻¹²` for `N ≥ 72`. -/
theorem rn_lower_cert (k : ℕ) (y P Q : ℝ) (hy : y = (k : ℝ) + 72)
    (hP : P = 2 * y ^ 2 + 2 * y) (hQ : Q = 6 * y ^ 2 + 6 * y + 7) :
    (Q + 2) / (P * (Q + 2) + Q + 1) <
      (1 / 2 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 3 + 1 / 4 * (y⁻¹) ^ 4 - 1 / 12 * (y⁻¹) ^ 6 +
        1 / 12 * (y⁻¹) ^ 8 - 3 / 20 * (y⁻¹) ^ 10) - 210 * (y⁻¹) ^ 12 := by
  subst hP hQ
  have hypos : 0 < y := by rw [hy]; positivity
  have hy0 : y ≠ 0 := hypos.ne'
  have hden : 0 < (2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 2) +
      (6 * y ^ 2 + 6 * y + 7) + 1 := by
    positivity
  have hd0 := hden.ne'
  have key : ((1 / 2 * (y⁻¹) ^ 2 - 1 / 2 * (y⁻¹) ^ 3 + 1 / 4 * (y⁻¹) ^ 4 - 1 / 12 * (y⁻¹) ^ 6 +
        1 / 12 * (y⁻¹) ^ 8 - 3 / 20 * (y⁻¹) ^ 10) - 210 * (y⁻¹) ^ 12) -
      (6 * y ^ 2 + 6 * y + 7 + 2) /
        ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 2) + (6 * y ^ 2 + 6 * y + 7) + 1) =
      (32 * y ^ 6 - 96 * y ^ 5 - 151484 * y ^ 4 - 302616 * y ^ 3 - 453672 * y ^ 2 -
        302400 * y - 100800) / (60 * y ^ 12 *
        ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 2) + (6 * y ^ 2 + 6 * y + 7) + 1)) := by
    field_simp
    ring
  have hnum : 0 < 32 * y ^ 6 - 96 * y ^ 5 - 151484 * y ^ 4 - 302616 * y ^ 3 - 453672 * y ^ 2 -
        302400 * y - 100800 := by
    have e : 32 * y ^ 6 - 96 * y ^ 5 - 151484 * y ^ 4 - 302616 * y ^ 3 - 453672 * y ^ 2 -
        302400 * y - 100800 =
        32 * (k : ℝ) ^ 6 + 13728 * (k : ℝ) ^ 5 + 2302276 * (k : ℝ) ^ 4 +
          189972072 * (k : ℝ) ^ 3 + 7763555736 * (k : ℝ) ^ 2 + 127668419136 * (k : ℝ) +
          86014403136 := by
      rw [hy]; ring
    rw [e]; positivity
  have hpos := div_pos hnum (by positivity : (0 : ℝ) < 60 * y ^ 12 *
    ((2 * y ^ 2 + 2 * y) * (6 * y ^ 2 + 6 * y + 7 + 2) + (6 * y ^ 2 + 6 * y + 7) + 1))
  rw [← key] at hpos
  linarith

/-- **The first four partial quotients of `R_N = ∑_{m > N} m⁻³`**, for every `N ≥ 72`. -/
theorem rnTail_partialQuotients (N : ℕ) (hN : 72 ≤ N) :
    realPQ 0 (rnTail N) = 0 ∧
      realPQ 1 (rnTail N) = 2 * (N : ℝ) ^ 2 + 2 * N ∧
      realPQ 2 (rnTail N) = 1 ∧
      realPQ 3 (rnTail N) = 6 * (N : ℝ) ^ 2 + 6 * N + 7 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hy : ((k + 72 : ℕ) : ℝ) = (k : ℝ) + 72 := by simp
  have happrox := rnTail_sub_phi (k + 72) (by omega)
  rw [rnP_phi, hy] at happrox
  have habs := abs_le.mp happrox
  have hU := rn_upper_cert k ((k : ℝ) + 72) _ _ rfl rfl rfl
  have hL := rn_lower_cert k ((k : ℝ) + 72) _ _ rfl rfl rfl
  have hpy : (((2 * (k + 72) ^ 2 + 2 * (k + 72) : ℕ)) : ℝ) =
      2 * ((k : ℝ) + 72) ^ 2 + 2 * ((k : ℝ) + 72) := by push_cast <;> ring
  have hqy : (((6 * (k + 72) ^ 2 + 6 * (k + 72) + 7 : ℕ)) : ℝ) =
      6 * ((k : ℝ) + 72) ^ 2 + 6 * ((k : ℝ) + 72) + 7 := by push_cast <;> ring
  have h := cf_three (2 * (k + 72) ^ 2 + 2 * (k + 72)) (6 * (k + 72) ^ 2 + 6 * (k + 72) + 7)
    (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) (rnTail (k + 72))
    (by rw [hpy, hqy]; linarith [habs.1]) (by rw [hpy, hqy]; linarith [habs.2])
  rw [hpy, hqy] at h
  rw [hy]
  exact h

end QPCF
