import Gamma.Dictionary

/-! # Auxiliary lemmas of the exposition

Formal counterparts of auxiliary lemmas stated in the text:

* `basicClopen_subset_iff`, `basicClopen_eq_empty_iff`, `basicClopen_eq_univ_iff`
  (with `basicClopen_inter`, `basicClopen_union`, `basicClopen_compl`,
  `basicClopen_eq_iff` of `Gamma/Dictionary.lean`): the lemma on `Ŝ`;
* `laurentPoly_bound`: the bound for a Laurent polynomial evaluated at `n`;
* `eval_sub_eval_isInt`: residues of a rational polynomial with integral multiple;
* `govAtGamma_polyBound`: a governed sequence is polynomially bounded at its regime;
* `eventuallyPeriodic_const_on_class`, `eventuallyPeriodic_residueClass`,
  `eventuallyPeriodic_of_finite`, `eventuallyPeriodic_of_cofinite`
  (with `eventuallyPeriodic_compl`, `_union`, `_inter` of `Gamma/Structure.lean`):
  the lemma on eventually periodic sets.
-/

namespace QPCF.Gamma

open Filter
open scoped LaurentSeries BigOperators

set_option autoImplicit false

variable (B : GoverningStructure)

/-! ## Basic clopens -/

/-- `Ŝ ⊆ T̂` exactly when `S \ T` is finite. -/
theorem basicClopen_subset_iff (S T : BSet B) :
    basicClopen B S ⊆ basicClopen B T ↔ (S.1 \ T.1).Finite := by
  constructor
  · intro hsub
    by_contra hinf
    have hB : S.1 \ T.1 ∈ B := by
      rw [Set.diff_eq]; exact B.inter_mem S.2 (B.compl_mem T.2)
    obtain ⟨U, hU⟩ := exists_free_ultrafilter_containing B hB hinf
    have hUS : U ∈ basicClopen B S :=
      (U.1.superset_mem (T := S) Set.diff_subset hU : U.1.Mem S)
    have hUT : U ∈ basicClopen B T := hsub hUS
    have hc : U.1.Mem ⟨T.1ᶜ, B.compl_mem T.2⟩ :=
      U.1.superset_mem (S := ⟨S.1 \ T.1, hB⟩) (fun n (hn : n ∈ S.1 \ T.1) => hn.2) hU
    exact ((U.1.compl_mem_iff_not_mem T).mp hc) hUT
  · intro hfin U hU
    have hD : (S.1 \ T.1)ᶜ ∈ B := cofinite_mem B (by rw [compl_compl]; exact hfin)
    have hDU : U.1.Mem ⟨(S.1 \ T.1)ᶜ, hD⟩ := U.2 _ (by rw [compl_compl]; exact hfin)
    show U.1.Mem T
    refine U.1.superset_mem ?_ (U.1.inter_mem hU hDU)
    intro n hn
    by_contra hT
    exact hn.2 ⟨hn.1, hT⟩

/-- `Ŝ = ∅` exactly when `S` is finite. -/
theorem basicClopen_eq_empty_iff (S : BSet B) :
    basicClopen B S = ∅ ↔ S.1.Finite := by
  rw [← basicClopen_empty B, basicClopen_eq_iff]
  simp [Set.symmDiff_def]

/-- `Ŝ = X_B` exactly when `S` is cofinite. -/
theorem basicClopen_eq_univ_iff (S : BSet B) :
    basicClopen B S = Set.univ ↔ S.1ᶜ.Finite := by
  rw [← Set.compl_empty_iff, ← basicClopen_compl, basicClopen_eq_empty_iff]

/-! ## Laurent polynomials, residues, polynomial bounds -/

/-- `|∑_{k=u}^{v} h_k n^{-k}| ≤ (∑ |h_k|) n^{-u}` for `n ≥ 1`. -/
theorem laurentPoly_bound (h : ℤ → ℚ) (u v : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc u v, (h k : ℝ) * (n : ℝ) ^ (-k)| ≤
      (∑ k ∈ Finset.Icc u v, |(h k : ℝ)|) * (n : ℝ) ^ (-u) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  rw [abs_mul, abs_of_pos (zpow_pos (by linarith : (0 : ℝ) < n) (-k))]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hN (by omega)) (abs_nonneg _)

/-- If `D q ∈ ℤ[x]` and `n ≡ n' (mod D)`, then `q(n) - q(n') ∈ ℤ`; so the fractional
part of `q(n)` depends only on `n mod D`. -/
theorem eval_sub_eval_isInt (q : Polynomial ℚ) (D : ℕ) (hD : 1 ≤ D) (P : Polynomial ℤ)
    (hP : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q) (n n' : ℤ)
    (h : n ≡ n' [ZMOD D]) : ∃ z : ℤ, q.eval (n : ℚ) - q.eval (n' : ℚ) = z := by
  have hdvd1 : (n - n') ∣ P.eval n - P.eval n' := Polynomial.sub_dvd_eval_sub n n' P
  have hdvd2 : (D : ℤ) ∣ n - n' := h.symm.dvd
  obtain ⟨z, hz⟩ := dvd_trans hdvd2 hdvd1
  have e1 := congrArg (Polynomial.eval (n : ℚ)) hP
  have e2 := congrArg (Polynomial.eval (n' : ℚ)) hP
  rw [Polynomial.eval_intCast_map, Polynomial.eval_mul, Polynomial.eval_C] at e1 e2
  simp only [eq_intCast] at e1 e2
  refine ⟨z, ?_⟩
  have hD0 : (D : ℚ) ≠ 0 := by
    have : (0 : ℚ) < D := by exact_mod_cast hD
    exact this.ne'
  apply mul_left_cancel₀ hD0
  rw [mul_sub, ← e1, ← e2]
  exact_mod_cast hz

/-- A sequence governed at a regime by `g` with `ord g ≥ -d` is `O(n^d)` on a member
of the regime. -/
theorem govAtGamma_polyBound {U : gammaRemainder B} {g : ℚ⸨X⸩} {a : ℕ → ℝ}
    (h : GovAtGamma B U g a) (d : ℕ) (hd : -(d : ℤ) ≤ g.order) :
    ∃ C : ℝ, ∃ S : BSet B, U.1.Mem S ∧ ∀ n ∈ S.1, 1 ≤ n → |a n| ≤ C * (n : ℝ) ^ d := by
  obtain ⟨C, S, hS, hb⟩ := h (-(d : ℤ) - 1)
  refine ⟨C, S, hS, fun n hn hn1 => ?_⟩
  have h0 : QPCF.pval g (-(d : ℤ) - 1) n = 0 := by
    rw [QPCF.pval_eq_finset_sum, Finset.Icc_eq_empty (by omega)]
    simp
  have e : -((-(d : ℤ) - 1) + 1) = (d : ℤ) := by ring
  have hb' := hb n hn hn1
  rw [h0, sub_zero, e, zpow_natCast] at hb'
  exact hb'

/-! ## Eventually periodic sets -/

/-- Above the threshold, membership is constant on each residue class mod the period. -/
theorem eventuallyPeriodic_const_on_class (χ : ℕ → Bool) (N p : ℕ)
    (hper : ∀ n, N ≤ n → χ (n + p) = χ n) :
    ∀ n m, N ≤ n → N ≤ m → n % p = m % p → χ n = χ m := by
  have hstep : ∀ n j, N ≤ n → χ (n + p * j) = χ n := by
    intro n j hn
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + p * (j + 1) = (n + p * j) + p by ring, hper _ (by omega), ih]
  intro n m hn hm hnm
  rcases le_total n m with hle | hle
  · have hd : p ∣ m - n := (Nat.modEq_iff_dvd' hle).mp hnm
    obtain ⟨j, hj⟩ := hd
    rw [show m = n + p * j by omega, hstep n j hn]
  · have hd : p ∣ n - m := (Nat.modEq_iff_dvd' hle).mp hnm.symm
    obtain ⟨j, hj⟩ := hd
    rw [show n = m + p * j by omega, hstep m j hm]

/-- Residue classes are eventually periodic. -/
theorem eventuallyPeriodic_residueClass (D r : ℕ) (hD : 0 < D) :
    EventuallyPeriodic {n | n % D = r} := by
  refine ⟨fun n => decide (n % D = r), by ext n; simp, 0, D, hD, fun n _ => ?_⟩
  simp [Nat.add_mod_right]

/-- Finite sets are eventually periodic. -/
theorem eventuallyPeriodic_of_finite {S : Set ℕ} (hS : S.Finite) : EventuallyPeriodic S := by
  classical
  obtain ⟨N, hN⟩ := hS.bddAbove
  refine ⟨fun n => decide (n ∈ S), by ext n; simp, N + 1, 1, one_pos, fun n hn => ?_⟩
  have h1 : n + 1 ∉ S := fun h => by have := hN h; omega
  have h2 : n ∉ S := fun h => by have := hN h; omega
  simp [h1, h2]

/-- Cofinite sets are eventually periodic. -/
theorem eventuallyPeriodic_of_cofinite {S : Set ℕ} (hS : Sᶜ.Finite) : EventuallyPeriodic S := by
  have h := eventuallyPeriodic_compl (eventuallyPeriodic_of_finite hS)
  rwa [compl_compl] at h

end QPCF.Gamma
