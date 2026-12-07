import RequestProject.QPCF.FormalStabilityI

/-! # Partial quotients from an interval

`cfE a k z = [a₀; a₁, …, a_{k-1}, z]`.  If `a₁, …, a_{k-1} ≥ 1`, `b ≥ 1` (when
`k ≥ 1`), and `x` lies strictly between `[a₀; …, a_{k-1}, b]` and
`[a₀; …, a_{k-1}, b+1]`, then `PQᵢ(x) = aᵢ` for `i < k` and `PQ_k(x) = b`
(`pq_of_between`).  This is the tool used to certify partial-quotient laws of
explicit sequences from two-sided bounds.
-/

namespace QPCF

set_option autoImplicit false

/-- `[a₀; a₁, …, a_{k-1}, z]`. -/
noncomputable def cfE : (ℕ → ℤ) → ℕ → ℝ → ℝ
  | _, 0, z => z
  | a, k + 1, z => (a 0 : ℝ) + (cfE (fun i => a (i + 1)) k z)⁻¹

/-- `x` lies strictly between `u` and `v`, in either order. -/
def StrictBetween (u v x : ℝ) : Prop := (u < x ∧ x < v) ∨ (v < x ∧ x < u)

theorem cfE_zero (a : ℕ → ℤ) (z : ℝ) : cfE a 0 z = z := rfl

theorem cfE_succ (a : ℕ → ℤ) (k : ℕ) (z : ℝ) :
    cfE a (k + 1) z = (a 0 : ℝ) + (cfE (fun i => a (i + 1)) k z)⁻¹ := rfl

theorem cfE_ge_one (k : ℕ) : ∀ (a : ℕ → ℤ), (∀ i < k, 1 ≤ a i) →
    ∀ z : ℝ, 1 ≤ z → 1 ≤ cfE a k z := by
  induction k with
  | zero => intro a _ z hz; exact hz
  | succ k ih =>
    intro a ha z hz
    rw [cfE_succ]
    have h1 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0 (by omega)
    have h2 := ih (fun i => a (i + 1)) (fun i hi => ha (i + 1) (by omega)) z hz
    have h3 : 0 ≤ (cfE (fun i => a (i + 1)) k z)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith

theorem realGaussIter_succ_apply (m : ℕ) (x : ℝ) :
    realGaussIter (m + 1) x = realGaussIter m ((Int.fract x)⁻¹) := by
  show (realGauss.gauss)^[m + 1] x = (realGauss.gauss)^[m] ((Int.fract x)⁻¹)
  rw [Function.iterate_succ_apply, realGauss_gauss_eq]

theorem realPQ_succ_apply (m : ℕ) (x : ℝ) :
    realPQ (m + 1) x = realPQ m ((Int.fract x)⁻¹) := by
  unfold realPQ; rw [realGaussIter_succ_apply]

/-- **Partial quotients from an interval.** -/
theorem pq_of_between (k : ℕ) : ∀ (a : ℕ → ℤ) (b : ℤ) (x : ℝ),
    (∀ i, 1 ≤ i → i < k → 1 ≤ a i) → (0 < k → 1 ≤ b) →
    StrictBetween (cfE a k b) (cfE a k ((b : ℝ) + 1)) x →
    (∀ i < k, realPQ i x = a i) ∧ realPQ k x = b := by
  induction k with
  | zero =>
    intro a b x _ _ hx
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [cfE_zero, cfE_zero] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold realPQ
      rw [realGaussIter_zero, Int.floor_eq_iff.mpr ⟨h1.le, h2⟩]
    · linarith
  | succ k ih =>
    intro a b x ha hb hx
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb (Nat.succ_pos k)
    set a' : ℕ → ℤ := fun i => a (i + 1) with ha'
    have ha'1 : ∀ i < k, 1 ≤ a' i := fun i hi => ha (i + 1) (by omega) (by omega)
    have hU := cfE_ge_one k a' ha'1 b hb1
    have hV := cfE_ge_one k a' ha'1 ((b : ℝ) + 1) (by linarith)
    rw [cfE_succ, cfE_succ] at hx
    set U := cfE a' k b with hUdef
    set V := cfE a' k ((b : ℝ) + 1) with hVdef
    have hUpos : 0 < U := by linarith
    have hVpos : 0 < V := by linarith
    have hUi : U⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU
    have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV
    have hUi0 : 0 < U⁻¹ := inv_pos.mpr hUpos
    have hVi0 : 0 < V⁻¹ := inv_pos.mpr hVpos
    have hxa : (a 0 : ℝ) < x ∧ x < (a 0 : ℝ) + 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hfl : ⌊x⌋ = a 0 := Int.floor_eq_iff.mpr ⟨hxa.1.le, hxa.2⟩
    have hfr : Int.fract x = x - a 0 := by
      show x - ((⌊x⌋ : ℤ) : ℝ) = x - a 0
      rw [hfl]
    have hy0 : 0 < x - a 0 := by linarith [hxa.1]
    have hx' : StrictBetween U V (x - a 0)⁻¹ := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        constructor
        · have h := (inv_lt_inv₀ hy0 hVi0).mpr (by linarith : x - a 0 < V⁻¹)
          rwa [inv_inv] at h
        · have h := (inv_lt_inv₀ hUi0 hy0).mpr (by linarith : U⁻¹ < x - a 0)
          rwa [inv_inv] at h
      · left
        constructor
        · have h := (inv_lt_inv₀ hy0 hUi0).mpr (by linarith : x - a 0 < U⁻¹)
          rwa [inv_inv] at h
        · have h := (inv_lt_inv₀ hVi0 hy0).mpr (by linarith : V⁻¹ < x - a 0)
          rwa [inv_inv] at h
    have hk : 0 < k → 1 ≤ b := fun _ => hb (Nat.succ_pos k)
    obtain ⟨h1, h2⟩ := ih a' b ((x - a 0)⁻¹) (fun i hi1 hi2 => ha'1 i hi2) hk hx'
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · unfold realPQ; rw [realGaussIter_zero, hfl]
      · rw [realPQ_succ_apply, hfr, h1 i (by omega)]
    · rw [realPQ_succ_apply, hfr, h2]

end QPCF
