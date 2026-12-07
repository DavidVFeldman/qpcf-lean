import Gamma.CFInterval

/-! # Worked examples: partial-quotient laws certified from two-sided bounds

* `sqrtOneAdd_partialQuotients`: `√(1 + 1/n) = [1; 2n, 2, 2n, 2, …]` for every `n ≥ 1`.
* `sqrtNinth_*`: the laws of `√(n²/9 + 1)` on the classes of the residue-class
  example: `n ≡ 0 (mod 3)` through depth 3 (all `n ≥ 3`), `n ≡ 1 (mod 3)` through
  depth 2 (`n ≥ 25`), `n ≡ 2 (mod 3)` through depth 2 (`n ≥ 20`), and the classes
  `n ≡ 4, 5 (mod 27)` through depth 3 (`n ≥ 31`, `n ≥ 32`).
* `expInv_partialQuotients`: `e^{1/n} = [1; n-1, 1, 1, 3n-1, 1, 1, 5n-1, …]` through
  depth 7 for every `n ≥ 2`.

Each law is reduced by `pq_of_between` to two inequalities between `x` and the two
continued fractions that end in `b` and `b + 1`; after clearing denominators each
inequality is the positivity of a polynomial with nonnegative coefficients in the
parameter.  For `√` the inequalities are compared after squaring; for `e^{1/n}` the
ten-term Taylor polynomial with Mathlib's remainder bound `Real.exp_bound` is used.
-/

namespace QPCF

open Finset

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `√(n²/9 + 1)`. -/
noncomputable def sqrtNinth (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) ^ 2 / 9 + 1)

/-- `e^{1/n}`. -/
noncomputable def expInv (n : ℕ) : ℝ := Real.exp (1 / (n : ℝ))

/-- `√(1 + 1/n)`. -/
noncomputable def sqrtOneAdd (n : ℕ) : ℝ := Real.sqrt (1 + 1 / (n : ℝ))

/-- **`√(1 + 1/n) = [1; 2n, 2, 2n, 2, …]`** for every `n ≥ 1`. -/
theorem sqrtOneAdd_partialQuotients (n : ℕ) (hn : 1 ≤ n) :
    realPQ 0 (sqrtOneAdd n) = 1 ∧
      ∀ m : ℕ, realPQ (2 * m + 1) (sqrtOneAdd n) = 2 * (n : ℝ) ∧
        realPQ (2 * m + 2) (sqrtOneAdd n) = 2 := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < n := by linarith
  set x : ℝ := sqrtOneAdd n with hxdef
  have hsq : x ^ 2 = 1 + 1 / (n : ℝ) := by
    rw [hxdef, sqrtOneAdd, Real.sq_sqrt (by positivity)]
  have hxnn : 0 ≤ x := Real.sqrt_nonneg _
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 < x := by nlinarith
  have hxu : x < 1 + 1 / (2 * (n : ℝ)) := by
    have h : (1 + 1 / (2 * (n : ℝ))) ^ 2 = 1 + 1 / (n : ℝ) + 1 / (4 * (n : ℝ) ^ 2) := by
      field_simp <;> ring
    have h4 : 0 < 1 / (4 * (n : ℝ) ^ 2) := by positivity
    have hc : 0 < 1 + 1 / (2 * (n : ℝ)) := by positivity
    nlinarith [sq_nonneg (x - (1 + 1 / (2 * (n : ℝ))))]
  have hhalf : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- depth 0
  have hfl0 : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfr0 : Int.fract x = x - 1 := by
    show x - ((⌊x⌋ : ℤ) : ℝ) = x - 1
    rw [hfl0]; push_cast <;> ring
  -- y = 1/(x-1) = n(x+1)
  have hx1pos : 0 < x - 1 := by linarith
  have hnx : (n : ℝ) * (x ^ 2 - 1) = 1 := by
    rw [hsq]; field_simp <;> ring
  have hy : (x - 1)⁻¹ = (n : ℝ) * x + n := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hnx
  set y : ℝ := (n : ℝ) * x + n with hydef
  have hfly : ⌊y⌋ = 2 * (n : ℤ) := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast; nlinarith
    · push_cast
      have : (n : ℝ) * x < n * (1 + 1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hxu hNpos
      have e : (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) = n + 1 / 2 := by field_simp <;> ring
      linarith
  have hfry : Int.fract y = (n : ℝ) * (x - 1) := by
    show y - ((⌊y⌋ : ℤ) : ℝ) = _
    rw [hfly, hydef]; push_cast <;> ring
  have hGy : (Int.fract y)⁻¹ = x + 1 := by
    rw [hfry]
    apply inv_eq_of_mul_eq_one_right
    linear_combination hnx
  have hflx1 : ⌊x + 1⌋ = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfrx1 : Int.fract (x + 1) = x - 1 := by
    show (x + 1) - ((⌊x + 1⌋ : ℤ) : ℝ) = x - 1
    rw [hflx1]; push_cast <;> ring
  have hG2 : (Int.fract (x + 1))⁻¹ = y := by rw [hfrx1, hy]
  -- the orbit
  have hit1 : realGaussIter 1 x = y := by
    rw [realGaussIter_succ_apply, realGaussIter_zero, hfr0, hy]
  have hper : ∀ m : ℕ, realGaussIter (2 * m + 1) x = y ∧ realGaussIter (2 * m + 2) x = x + 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using hit1, ?_⟩
      show realGaussIter (1 + 1) x = x + 1
      rw [realGaussIter_succ, hit1, realGauss_gauss_eq, hGy]
    | succ m ih =>
      have e1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
      have e2 : 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 := by ring
      have h1 : realGaussIter (2 * (m + 1) + 1) x = y := by
        rw [e1, realGaussIter_succ, ih.2, realGauss_gauss_eq, hG2]
      refine ⟨h1, ?_⟩
      rw [e2, realGaussIter_succ, h1, realGauss_gauss_eq, hGy]
  refine ⟨?_, fun m => ⟨?_, ?_⟩⟩
  · unfold realPQ; rw [realGaussIter_zero, hfl0]; simp
  · unfold realPQ; rw [(hper m).1, hfly]; push_cast <;> ring
  · unfold realPQ; rw [(hper m).2, hflx1]; simp

theorem sqrtNinth_class0 (k : ℕ) :
    realPQ 0 (sqrtNinth (3 * (k + 1))) = (k : ℝ) + 1 ∧
      realPQ 1 (sqrtNinth (3 * (k + 1))) = 2 * ((k : ℝ) + 1) ∧
      realPQ 2 (sqrtNinth (3 * (k + 1))) = 2 * ((k : ℝ) + 1) ∧
      realPQ 3 (sqrtNinth (3 * (k + 1))) = 2 * ((k : ℝ) + 1) := by
  have hs : ((((3 * (k + 1)) : ℕ) : ℝ)) ^ 2 / 9 + 1 = (k : ℝ)^2 + 2*(k : ℝ) + 2 := by push_cast <;> ring
  have hlo : cfE (fun i => ([(k : ℤ) + 1, 2*(k : ℤ) + 2, 2*(k : ℤ) + 2] : List ℤ).getD i 0) 3 (((2*(k : ℤ) + 2 : ℤ) : ℝ) + 1) = (8*(k : ℝ)^4 + 36*(k : ℝ)^3 + 68*(k : ℝ)^2 + 63*(k : ℝ) + 24) / (8*(k : ℝ)^3 + 28*(k : ℝ)^2 + 36*(k : ℝ) + 17) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([(k : ℤ) + 1, 2*(k : ℤ) + 2, 2*(k : ℤ) + 2] : List ℤ).getD i 0) 3 ((2*(k : ℤ) + 2 : ℤ) : ℝ) = (8*(k : ℝ)^4 + 32*(k : ℝ)^3 + 56*(k : ℝ)^2 + 48*(k : ℝ) + 17) / (8*(k : ℝ)^3 + 24*(k : ℝ)^2 + 28*(k : ℝ) + 12) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hx_lo : (8*(k : ℝ)^4 + 36*(k : ℝ)^3 + 68*(k : ℝ)^2 + 63*(k : ℝ) + 24) / (8*(k : ℝ)^3 + 28*(k : ℝ)^2 + 36*(k : ℝ) + 17) < Real.sqrt ((k : ℝ)^2 + 2*(k : ℝ) + 2) := by
    rw [Real.lt_sqrt (by positivity)]
    have key : ((k : ℝ)^2 + 2*(k : ℝ) + 2) - ((8*(k : ℝ)^4 + 36*(k : ℝ)^3 + 68*(k : ℝ)^2 + 63*(k : ℝ) + 24) / (8*(k : ℝ)^3 + 28*(k : ℝ)^2 + 36*(k : ℝ) + 17)) ^ 2 = (2*(k : ℝ) + 2) / (64*(k : ℝ)^6 + 448*(k : ℝ)^5 + 1360*(k : ℝ)^4 + 2288*(k : ℝ)^3 + 2248*(k : ℝ)^2 + 1224*(k : ℝ) + 289) := by
      field_simp <;> ring
    have : (0 : ℝ) < (2*(k : ℝ) + 2) / (64*(k : ℝ)^6 + 448*(k : ℝ)^5 + 1360*(k : ℝ)^4 + 2288*(k : ℝ)^3 + 2248*(k : ℝ)^2 + 1224*(k : ℝ) + 289) := by positivity
    linarith
  have hx_hi : Real.sqrt ((k : ℝ)^2 + 2*(k : ℝ) + 2) < (8*(k : ℝ)^4 + 32*(k : ℝ)^3 + 56*(k : ℝ)^2 + 48*(k : ℝ) + 17) / (8*(k : ℝ)^3 + 24*(k : ℝ)^2 + 28*(k : ℝ) + 12) := by
    rw [Real.sqrt_lt' (by positivity)]
    have key : ((8*(k : ℝ)^4 + 32*(k : ℝ)^3 + 56*(k : ℝ)^2 + 48*(k : ℝ) + 17) / (8*(k : ℝ)^3 + 24*(k : ℝ)^2 + 28*(k : ℝ) + 12)) ^ 2 - ((k : ℝ)^2 + 2*(k : ℝ) + 2) = (1) / (64*(k : ℝ)^6 + 384*(k : ℝ)^5 + 1024*(k : ℝ)^4 + 1536*(k : ℝ)^3 + 1360*(k : ℝ)^2 + 672*(k : ℝ) + 144) := by
      field_simp <;> ring
    have : (0 : ℝ) < (1) / (64*(k : ℝ)^6 + 384*(k : ℝ)^5 + 1024*(k : ℝ)^4 + 1536*(k : ℝ)^3 + 1360*(k : ℝ)^2 + 672*(k : ℝ) + 144) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := pq_of_between 3 (fun i => ([(k : ℤ) + 1, 2*(k : ℤ) + 2, 2*(k : ℤ) + 2] : List ℤ).getD i 0) (2*(k : ℤ) + 2) (sqrtNinth (3 * (k + 1)))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hhi, hlo]; unfold sqrtNinth; rw [hs]; exact Or.inr ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h1 2 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

theorem sqrtNinth_class4mod27 (k : ℕ) :
    realPQ 0 (sqrtNinth (27 * (k + 1) + 4)) = 9 * ((k : ℝ) + 1) + 1 ∧
      realPQ 1 (sqrtNinth (27 * (k + 1) + 4)) = 2 ∧
      realPQ 2 (sqrtNinth (27 * (k + 1) + 4)) = 1 ∧
      realPQ 3 (sqrtNinth (27 * (k + 1) + 4)) = 2 * (k : ℝ) + 1 := by
  have hs : ((((27 * (k + 1) + 4) : ℕ) : ℝ)) ^ 2 / 9 + 1 = 81*(k : ℝ)^2 + 186*(k : ℝ) + 970/9 := by push_cast <;> ring
  have hlo : cfE (fun i => ([9*(k : ℤ) + 10, 2, 1] : List ℤ).getD i 0) 3 (((2*(k : ℤ) + 1 : ℤ) : ℝ) + 1) = (54*(k : ℝ)^2 + 134*(k : ℝ) + 83) / (6*(k : ℝ) + 8) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([9*(k : ℤ) + 10, 2, 1] : List ℤ).getD i 0) 3 ((2*(k : ℤ) + 1 : ℤ) : ℝ) = (54*(k : ℝ)^2 + 107*(k : ℝ) + 52) / (6*(k : ℝ) + 5) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hx_lo : (54*(k : ℝ)^2 + 134*(k : ℝ) + 83) / (6*(k : ℝ) + 8) < Real.sqrt (81*(k : ℝ)^2 + 186*(k : ℝ) + 970/9) := by
    rw [Real.lt_sqrt (by positivity)]
    have key : (81*(k : ℝ)^2 + 186*(k : ℝ) + 970/9) - ((54*(k : ℝ)^2 + 134*(k : ℝ) + 83) / (6*(k : ℝ) + 8)) ^ 2 = (60*(k : ℝ) + 79) / (324*(k : ℝ)^2 + 864*(k : ℝ) + 576) := by
      field_simp <;> ring
    have : (0 : ℝ) < (60*(k : ℝ) + 79) / (324*(k : ℝ)^2 + 864*(k : ℝ) + 576) := by positivity
    linarith
  have hx_hi : Real.sqrt (81*(k : ℝ)^2 + 186*(k : ℝ) + 970/9) < (54*(k : ℝ)^2 + 107*(k : ℝ) + 52) / (6*(k : ℝ) + 5) := by
    rw [Real.sqrt_lt' (by positivity)]
    have key : ((54*(k : ℝ)^2 + 107*(k : ℝ) + 52) / (6*(k : ℝ) + 5)) ^ 2 - (81*(k : ℝ)^2 + 186*(k : ℝ) + 970/9) = (102*(k : ℝ) + 86) / (324*(k : ℝ)^2 + 540*(k : ℝ) + 225) := by
      field_simp <;> ring
    have : (0 : ℝ) < (102*(k : ℝ) + 86) / (324*(k : ℝ)^2 + 540*(k : ℝ) + 225) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := pq_of_between 3 (fun i => ([9*(k : ℤ) + 10, 2, 1] : List ℤ).getD i 0) (2*(k : ℤ) + 1) (sqrtNinth (27 * (k + 1) + 4))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hhi, hlo]; unfold sqrtNinth; rw [hs]; exact Or.inr ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h1 2 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

theorem sqrtNinth_class5mod27 (k : ℕ) :
    realPQ 0 (sqrtNinth (27 * (k + 1) + 5)) = 9 * ((k : ℝ) + 1) + 1 ∧
      realPQ 1 (sqrtNinth (27 * (k + 1) + 5)) = 1 ∧
      realPQ 2 (sqrtNinth (27 * (k + 1) + 5)) = 2 ∧
      realPQ 3 (sqrtNinth (27 * (k + 1) + 5)) = 2 * ((k : ℝ) + 1) := by
  have hs : ((((27 * (k + 1) + 5) : ℕ) : ℝ)) ^ 2 / 9 + 1 = 81*(k : ℝ)^2 + 192*(k : ℝ) + 1033/9 := by push_cast <;> ring
  have hlo : cfE (fun i => ([9*(k : ℤ) + 10, 1, 2] : List ℤ).getD i 0) 3 (((2*(k : ℤ) + 2 : ℤ) : ℝ) + 1) = (54*(k : ℝ)^2 + 154*(k : ℝ) + 107) / (6*(k : ℝ) + 10) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([9*(k : ℤ) + 10, 1, 2] : List ℤ).getD i 0) 3 ((2*(k : ℤ) + 2 : ℤ) : ℝ) = (54*(k : ℝ)^2 + 127*(k : ℝ) + 75) / (6*(k : ℝ) + 7) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hx_lo : (54*(k : ℝ)^2 + 154*(k : ℝ) + 107) / (6*(k : ℝ) + 10) < Real.sqrt (81*(k : ℝ)^2 + 192*(k : ℝ) + 1033/9) := by
    rw [Real.lt_sqrt (by positivity)]
    have key : (81*(k : ℝ)^2 + 192*(k : ℝ) + 1033/9) - ((54*(k : ℝ)^2 + 154*(k : ℝ) + 107) / (6*(k : ℝ) + 10)) ^ 2 = (156*(k : ℝ) + 259) / (324*(k : ℝ)^2 + 1080*(k : ℝ) + 900) := by
      field_simp <;> ring
    have : (0 : ℝ) < (156*(k : ℝ) + 259) / (324*(k : ℝ)^2 + 1080*(k : ℝ) + 900) := by positivity
    linarith
  have hx_hi : Real.sqrt (81*(k : ℝ)^2 + 192*(k : ℝ) + 1033/9) < (54*(k : ℝ)^2 + 127*(k : ℝ) + 75) / (6*(k : ℝ) + 7) := by
    rw [Real.sqrt_lt' (by positivity)]
    have key : ((54*(k : ℝ)^2 + 127*(k : ℝ) + 75) / (6*(k : ℝ) + 7)) ^ 2 - (81*(k : ℝ)^2 + 192*(k : ℝ) + 1033/9) = (6*(k : ℝ) + 8) / (324*(k : ℝ)^2 + 756*(k : ℝ) + 441) := by
      field_simp <;> ring
    have : (0 : ℝ) < (6*(k : ℝ) + 8) / (324*(k : ℝ)^2 + 756*(k : ℝ) + 441) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := pq_of_between 3 (fun i => ([9*(k : ℤ) + 10, 1, 2] : List ℤ).getD i 0) (2*(k : ℤ) + 2) (sqrtNinth (27 * (k + 1) + 5))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hhi, hlo]; unfold sqrtNinth; rw [hs]; exact Or.inr ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h1 2 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

theorem sqrtNinth_class1 (k : ℕ) :
    realPQ 0 (sqrtNinth (3 * (k + 8) + 1)) = (k : ℝ) + 8 ∧
      realPQ 1 (sqrtNinth (3 * (k + 8) + 1)) = 2 ∧
      realPQ 2 (sqrtNinth (3 * (k + 8) + 1)) = 1 := by
  have hs : ((((3 * (k + 8) + 1) : ℕ) : ℝ)) ^ 2 / 9 + 1 = (k : ℝ)^2 + 50*(k : ℝ)/3 + 634/9 := by push_cast <;> ring
  have hlo : cfE (fun i => ([(k : ℤ) + 8, 2] : List ℤ).getD i 0) 2 ((1 : ℤ) : ℝ) = (3*(k : ℝ) + 25) / (3) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([(k : ℤ) + 8, 2] : List ℤ).getD i 0) 2 (((1 : ℤ) : ℝ) + 1) = (5*(k : ℝ) + 42) / (5) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hx_lo : (3*(k : ℝ) + 25) / (3) < Real.sqrt ((k : ℝ)^2 + 50*(k : ℝ)/3 + 634/9) := by
    rw [Real.lt_sqrt (by positivity)]
    have key : ((k : ℝ)^2 + 50*(k : ℝ)/3 + 634/9) - ((3*(k : ℝ) + 25) / (3)) ^ 2 = (9) / (9) := by
      field_simp <;> ring
    have : (0 : ℝ) < (9) / (9) := by positivity
    linarith
  have hx_hi : Real.sqrt ((k : ℝ)^2 + 50*(k : ℝ)/3 + 634/9) < (5*(k : ℝ) + 42) / (5) := by
    rw [Real.sqrt_lt' (by positivity)]
    have key : ((5*(k : ℝ) + 42) / (5)) ^ 2 - ((k : ℝ)^2 + 50*(k : ℝ)/3 + 634/9) = (30*(k : ℝ) + 26) / (225) := by
      field_simp <;> ring
    have : (0 : ℝ) < (30*(k : ℝ) + 26) / (225) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := pq_of_between 2 (fun i => ([(k : ℤ) + 8, 2] : List ℤ).getD i 0) (1) (sqrtNinth (3 * (k + 8) + 1))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hlo, hhi]; unfold sqrtNinth; rw [hs]; exact Or.inl ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

theorem sqrtNinth_class2 (k : ℕ) :
    realPQ 0 (sqrtNinth (3 * (k + 6) + 2)) = (k : ℝ) + 6 ∧
      realPQ 1 (sqrtNinth (3 * (k + 6) + 2)) = 1 ∧
      realPQ 2 (sqrtNinth (3 * (k + 6) + 2)) = 2 := by
  have hs : ((((3 * (k + 6) + 2) : ℕ) : ℝ)) ^ 2 / 9 + 1 = (k : ℝ)^2 + 40*(k : ℝ)/3 + 409/9 := by push_cast <;> ring
  have hlo : cfE (fun i => ([(k : ℤ) + 6, 1] : List ℤ).getD i 0) 2 ((2 : ℤ) : ℝ) = (3*(k : ℝ) + 20) / (3) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([(k : ℤ) + 6, 1] : List ℤ).getD i 0) 2 (((2 : ℤ) : ℝ) + 1) = (4*(k : ℝ) + 27) / (4) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hx_lo : (3*(k : ℝ) + 20) / (3) < Real.sqrt ((k : ℝ)^2 + 40*(k : ℝ)/3 + 409/9) := by
    rw [Real.lt_sqrt (by positivity)]
    have key : ((k : ℝ)^2 + 40*(k : ℝ)/3 + 409/9) - ((3*(k : ℝ) + 20) / (3)) ^ 2 = (9) / (9) := by
      field_simp <;> ring
    have : (0 : ℝ) < (9) / (9) := by positivity
    linarith
  have hx_hi : Real.sqrt ((k : ℝ)^2 + 40*(k : ℝ)/3 + 409/9) < (4*(k : ℝ) + 27) / (4) := by
    rw [Real.sqrt_lt' (by positivity)]
    have key : ((4*(k : ℝ) + 27) / (4)) ^ 2 - ((k : ℝ)^2 + 40*(k : ℝ)/3 + 409/9) = (24*(k : ℝ) + 17) / (144) := by
      field_simp <;> ring
    have : (0 : ℝ) < (24*(k : ℝ) + 17) / (144) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := pq_of_between 2 (fun i => ([(k : ℤ) + 6, 1] : List ℤ).getD i 0) (2) (sqrtNinth (3 * (k + 6) + 2))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hlo, hhi]; unfold sqrtNinth; rw [hs]; exact Or.inl ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

theorem expInv_partialQuotients (j : ℕ) :
    realPQ 0 (expInv (j + 2)) = 1 ∧
      realPQ 1 (expInv (j + 2)) = (j : ℝ) + 1 ∧
      realPQ 2 (expInv (j + 2)) = 1 ∧
      realPQ 3 (expInv (j + 2)) = 1 ∧
      realPQ 4 (expInv (j + 2)) = 3 * (j : ℝ) + 5 ∧
      realPQ 5 (expInv (j + 2)) = 1 ∧
      realPQ 6 (expInv (j + 2)) = 1 ∧
      realPQ 7 (expInv (j + 2)) = 5 * (j : ℝ) + 9 := by
  have hn : (((j + 2 : ℕ)) : ℝ) = (j : ℝ) + 2 := by push_cast <;> ring
  have htpos : (0 : ℝ) < (1 / ((j : ℝ) + 2)) := by positivity
  have habs : |(1 / ((j : ℝ) + 2))| ≤ 1 := by
    rw [abs_of_pos htpos, div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hb0 := Real.exp_bound habs (n := 10) (by norm_num)
  have hsum : ∑ i ∈ Finset.range 10, (1 / ((j : ℝ) + 2)) ^ i / ((i.factorial : ℕ) : ℝ) = (1 / ((j : ℝ) + 2)) ^ 0 / 1 + (1 / ((j : ℝ) + 2)) ^ 1 / 1 + (1 / ((j : ℝ) + 2)) ^ 2 / 2 + (1 / ((j : ℝ) + 2)) ^ 3 / 6 + (1 / ((j : ℝ) + 2)) ^ 4 / 24 + (1 / ((j : ℝ) + 2)) ^ 5 / 120 + (1 / ((j : ℝ) + 2)) ^ 6 / 720 + (1 / ((j : ℝ) + 2)) ^ 7 / 5040 + (1 / ((j : ℝ) + 2)) ^ 8 / 40320 + (1 / ((j : ℝ) + 2)) ^ 9 / 362880 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] <;> ring
  have hb : |Real.exp (1 / ((j : ℝ) + 2)) - ((1 / ((j : ℝ) + 2)) ^ 0 / 1 + (1 / ((j : ℝ) + 2)) ^ 1 / 1 + (1 / ((j : ℝ) + 2)) ^ 2 / 2 + (1 / ((j : ℝ) + 2)) ^ 3 / 6 + (1 / ((j : ℝ) + 2)) ^ 4 / 24 + (1 / ((j : ℝ) + 2)) ^ 5 / 120 + (1 / ((j : ℝ) + 2)) ^ 6 / 720 + (1 / ((j : ℝ) + 2)) ^ 7 / 5040 + (1 / ((j : ℝ) + 2)) ^ 8 / 40320 + (1 / ((j : ℝ) + 2)) ^ 9 / 362880)| ≤ (1 / ((j : ℝ) + 2)) ^ 10 * (11 / 36288000) := by
    rw [hsum, abs_of_pos htpos] at hb0
    convert hb0 using 2 <;> norm_num [Nat.factorial]
  have hlow := (abs_le.mp hb).1
  have hupp := (abs_le.mp hb).2
  have hlo : cfE (fun i => ([1, (j : ℤ) + 1, 1, 1, 3*(j : ℤ) + 5, 1, 1] : List ℤ).getD i 0) 7 (((5*(j : ℤ) + 9 : ℤ) : ℝ) + 1) = (60*(j : ℝ)^3 + 396*(j : ℝ)^2 + 873*(j : ℝ) + 643) / (60*(j : ℝ)^3 + 336*(j : ℝ)^2 + 627*(j : ℝ) + 390) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have hhi : cfE (fun i => ([1, (j : ℤ) + 1, 1, 1, 3*(j : ℤ) + 5, 1, 1] : List ℤ).getD i 0) 7 ((5*(j : ℤ) + 9 : ℤ) : ℝ) = (60*(j : ℝ)^3 + 384*(j : ℝ)^2 + 819*(j : ℝ) + 582) / (60*(j : ℝ)^3 + 324*(j : ℝ)^2 + 585*(j : ℝ) + 353) := by
    simp [cfE_succ, cfE_zero]
    field_simp <;> ring
  have kA : ((1 / ((j : ℝ) + 2)) ^ 0 / 1 + (1 / ((j : ℝ) + 2)) ^ 1 / 1 + (1 / ((j : ℝ) + 2)) ^ 2 / 2 + (1 / ((j : ℝ) + 2)) ^ 3 / 6 + (1 / ((j : ℝ) + 2)) ^ 4 / 24 + (1 / ((j : ℝ) + 2)) ^ 5 / 120 + (1 / ((j : ℝ) + 2)) ^ 6 / 720 + (1 / ((j : ℝ) + 2)) ^ 7 / 5040 + (1 / ((j : ℝ) + 2)) ^ 8 / 40320 + (1 / ((j : ℝ) + 2)) ^ 9 / 362880) - (1 / ((j : ℝ) + 2)) ^ 10 * (11 / 36288000) - (60*(j : ℝ)^3 + 396*(j : ℝ)^2 + 873*(j : ℝ) + 643) / (60*(j : ℝ)^3 + 336*(j : ℝ)^2 + 627*(j : ℝ) + 390) = (302400*(j : ℝ)^7 + 4363200*(j : ℝ)^6 + 26989200*(j : ℝ)^5 + 92778000*(j : ℝ)^4 + 191423640*(j : ℝ)^3 + 237051204*(j : ℝ)^2 + 163140303*(j : ℝ) + 48133710) / (2177280000*(j : ℝ)^13 + 55738368000*(j : ℝ)^12 + 658518336000*(j : ℝ)^11 + 4754090880000*(j : ℝ)^10 + 23399228160000*(j : ℝ)^9 + 82915176960000*(j : ℝ)^8 + 217620006912000*(j : ℝ)^7 + 428342390784000*(j : ℝ)^6 + 632282112000000*(j : ℝ)^5 + 691295109120000*(j : ℝ)^4 + 544145817600000*(j : ℝ)^3 + 292013309952000*(j : ℝ)^2 + 95758516224000*(j : ℝ) + 14491975680000) := by
    field_simp <;> ring
  have kB : (60*(j : ℝ)^3 + 384*(j : ℝ)^2 + 819*(j : ℝ) + 582) / (60*(j : ℝ)^3 + 324*(j : ℝ)^2 + 585*(j : ℝ) + 353) - (((1 / ((j : ℝ) + 2)) ^ 0 / 1 + (1 / ((j : ℝ) + 2)) ^ 1 / 1 + (1 / ((j : ℝ) + 2)) ^ 2 / 2 + (1 / ((j : ℝ) + 2)) ^ 3 / 6 + (1 / ((j : ℝ) + 2)) ^ 4 / 24 + (1 / ((j : ℝ) + 2)) ^ 5 / 120 + (1 / ((j : ℝ) + 2)) ^ 6 / 720 + (1 / ((j : ℝ) + 2)) ^ 7 / 5040 + (1 / ((j : ℝ) + 2)) ^ 8 / 40320 + (1 / ((j : ℝ) + 2)) ^ 9 / 362880) + (1 / ((j : ℝ) + 2)) ^ 10 * (11 / 36288000)) = (302400*(j : ℝ)^7 + 4406400*(j : ℝ)^6 + 27529200*(j : ℝ)^5 + 95592000*(j : ℝ)^4 + 199250040*(j : ℝ)^3 + 249305436*(j : ℝ)^2 + 173382865*(j : ℝ) + 51704317) / (2177280000*(j : ℝ)^13 + 55302912000*(j : ℝ)^12 + 648285120000*(j : ℝ)^11 + 4643884224000*(j : ℝ)^10 + 22680000000000*(j : ℝ)^9 + 79747234560000*(j : ℝ)^8 + 207698577408000*(j : ℝ)^7 + 405688227840000*(j : ℝ)^6 + 594282479616000*(j : ℝ)^5 + 644823244800000*(j : ℝ)^4 + 503735500800000*(j : ℝ)^3 + 268296634368000*(j : ℝ)^2 + 87323443200000*(j : ℝ) + 13117095936000) := by
    field_simp <;> ring
  have pA : (0 : ℝ) < (302400*(j : ℝ)^7 + 4363200*(j : ℝ)^6 + 26989200*(j : ℝ)^5 + 92778000*(j : ℝ)^4 + 191423640*(j : ℝ)^3 + 237051204*(j : ℝ)^2 + 163140303*(j : ℝ) + 48133710) / (2177280000*(j : ℝ)^13 + 55738368000*(j : ℝ)^12 + 658518336000*(j : ℝ)^11 + 4754090880000*(j : ℝ)^10 + 23399228160000*(j : ℝ)^9 + 82915176960000*(j : ℝ)^8 + 217620006912000*(j : ℝ)^7 + 428342390784000*(j : ℝ)^6 + 632282112000000*(j : ℝ)^5 + 691295109120000*(j : ℝ)^4 + 544145817600000*(j : ℝ)^3 + 292013309952000*(j : ℝ)^2 + 95758516224000*(j : ℝ) + 14491975680000) := by positivity
  have pB : (0 : ℝ) < (302400*(j : ℝ)^7 + 4406400*(j : ℝ)^6 + 27529200*(j : ℝ)^5 + 95592000*(j : ℝ)^4 + 199250040*(j : ℝ)^3 + 249305436*(j : ℝ)^2 + 173382865*(j : ℝ) + 51704317) / (2177280000*(j : ℝ)^13 + 55302912000*(j : ℝ)^12 + 648285120000*(j : ℝ)^11 + 4643884224000*(j : ℝ)^10 + 22680000000000*(j : ℝ)^9 + 79747234560000*(j : ℝ)^8 + 207698577408000*(j : ℝ)^7 + 405688227840000*(j : ℝ)^6 + 594282479616000*(j : ℝ)^5 + 644823244800000*(j : ℝ)^4 + 503735500800000*(j : ℝ)^3 + 268296634368000*(j : ℝ)^2 + 87323443200000*(j : ℝ) + 13117095936000) := by positivity
  have hx_lo : (60*(j : ℝ)^3 + 396*(j : ℝ)^2 + 873*(j : ℝ) + 643) / (60*(j : ℝ)^3 + 336*(j : ℝ)^2 + 627*(j : ℝ) + 390) < Real.exp (1 / ((j : ℝ) + 2)) := by linarith
  have hx_hi : Real.exp (1 / ((j : ℝ) + 2)) < (60*(j : ℝ)^3 + 384*(j : ℝ)^2 + 819*(j : ℝ) + 582) / (60*(j : ℝ)^3 + 324*(j : ℝ)^2 + 585*(j : ℝ) + 353) := by linarith
  obtain ⟨h1, h2⟩ := pq_of_between 7 (fun i => ([1, (j : ℤ) + 1, 1, 1, 3*(j : ℤ) + 5, 1, 1] : List ℤ).getD i 0) (5*(j : ℤ) + 9) (expInv (j + 2))
    (by intro i hi1 hi2; interval_cases i <;> simp <;> omega)
    (fun _ => by omega)
    (by rw [hhi, hlo]; unfold expInv; rw [hn]; exact Or.inr ⟨hx_lo, hx_hi⟩)
  exact ⟨by rw [h1 0 (by norm_num)]; simp <;> ring, by rw [h1 1 (by norm_num)]; simp <;> ring, by rw [h1 2 (by norm_num)]; simp <;> ring, by rw [h1 3 (by norm_num)]; simp <;> ring, by rw [h1 4 (by norm_num)]; simp <;> ring, by rw [h1 5 (by norm_num)]; simp <;> ring, by rw [h1 6 (by norm_num)]; simp <;> ring, by rw [h2]; simp <;> ring⟩

end QPCF
