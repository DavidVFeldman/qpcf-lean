import Gamma.GaussStep

/-! # Partial quotients of a sequence with irrational expansions

For a continuous family `F` governing `a` whose value at every regime is irrational
(not the expansion of a rational function), the corrected formal fractional part is
nowhere zero, and the formal Gauss step preserves irrationality.  So the Gauss step
(`gamma_gauss_step`) applies at every depth, without further hypothesis.

At a regime `U` with thread `t`, put `L₀ = F U` and `L_{j+1} = 1 / {L_j}_t`, the
formal Gauss step read along `t` (`gammaGaussIterValue`); the corrected formal floor
of `L_j` along `t` is `gammaPQValue`.  The main theorem
(`gamma_partialQuotients_of_irrational`) says that for every `j` the complete
quotients `n ↦ Gʲ(a n)` and the partial quotients `n ↦ PQⱼ(a n)` are continuously
governed, and that every family governing them takes the values `L_j` and
`⌊L_j⌋_t` respectively at every regime.
-/

namespace QPCF

open Filter Topology
open scoped LaurentSeries BigOperators

set_option autoImplicit false

/-- The formal Gauss step of `L`, read along the thread `t`. -/
noncomputable def gaussAt (t : ZHat) (L : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  (fractFamilyValue (ContinuousMap.const ZHat L) t)⁻¹

/-- The corrected formal floor of `L`, read along the thread `t`. -/
noncomputable def floorAt (t : ZHat) (L : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  bfloorFamilyValue (ContinuousMap.const ZHat L) t

/-- An irrational series has nonzero corrected fractional part. -/
theorem fractFamilyValue_const_ne_zero {L : ℚ⸨X⸩} (t : ZHat) (h : ¬ IsRat L) :
    fractFamilyValue (ContinuousMap.const ZHat L) t ≠ 0 := by
  intro h0
  rw [fractFamilyValue_eq_bfract, bfract_eq_sub] at h0
  have hL : L = boffset L (canonicalFloorPeriod L) (canonicalFloorResidue L t) :=
    sub_eq_zero.mp h0
  apply h
  rw [hL]
  exact isRat_boffset _ _ _

/-- The formal Gauss step preserves irrationality. -/
theorem gaussAt_not_isRat {L : ℚ⸨X⸩} (t : ZHat) (h : ¬ IsRat L) :
    ¬ IsRat (gaussAt t L) := by
  intro hg
  apply h
  have hb : IsRat (bfract L (canonicalFloorPeriod L) (canonicalFloorResidue L t)) := by
    have h1 := IsRat.inv hg
    rw [gaussAt, inv_inv, fractFamilyValue_eq_bfract] at h1
    exact h1
  have hL : L = boffset L (canonicalFloorPeriod L) (canonicalFloorResidue L t) +
      bfract L (canonicalFloorPeriod L) (canonicalFloorResidue L t) := by
    rw [bfract_eq_sub]; ring
  rw [hL]
  exact IsRat.add (isRat_boffset _ _ _) hb

namespace Gamma

variable (B : GoverningStructure)

/-- The `j`-th formal complete quotient of `F` at `U`, read along the thread of `U`. -/
noncomputable def gammaGaussIterValue (F : C(gammaRemainder B, ℚ⸨X⸩)) (j : ℕ)
    (U : gammaRemainder B) : ℚ⸨X⸩ :=
  (gaussAt (gammaThreadOf B U))^[j] (F U)

/-- The `j`-th formal partial quotient of `F` at `U`: the corrected formal floor of
the `j`-th formal complete quotient, read along the thread of `U`. -/
noncomputable def gammaPQValue (F : C(gammaRemainder B, ℚ⸨X⸩)) (j : ℕ)
    (U : gammaRemainder B) : ℚ⸨X⸩ :=
  floorAt (gammaThreadOf B U) (gammaGaussIterValue B F j U)

/-- Governing families are unique. -/
theorem govGamma_unique {G H : C(gammaRemainder B, ℚ⸨X⸩)} {b : ℕ → ℝ}
    (hG : GovGamma B G b) (hH : GovGamma B H b) : G = H := by
  ext U k
  obtain ⟨C, S, hS, hb⟩ := hG U k
  obtain ⟨C', S', hS', hb'⟩ := hH U k
  have hInter : U.1.Mem ⟨S.1 ∩ S'.1, B.inter_mem S.2 S'.2⟩ := U.1.inter_mem hS hS'
  have hInf : (S.1 ∩ S'.1).Infinite := mem_infinite B U _ hInter
  exact gamma_coeff_eq_of_governance_intersection b (G U) (H U) k S.1 S'.1 hInf
    C C' hb hb' k le_rfl

variable {B}

theorem gammaGaussIterValue_not_isRat {F : C(gammaRemainder B, ℚ⸨X⸩)}
    (hirr : ∀ U, ¬ IsRat (F U)) (j : ℕ) (U : gammaRemainder B) :
    ¬ IsRat (gammaGaussIterValue B F j U) := by
  induction j with
  | zero => exact hirr U
  | succ j ih =>
    unfold gammaGaussIterValue at ih ⊢
    rw [Function.iterate_succ_apply']
    exact gaussAt_not_isRat _ ih

/-- The complete quotients of a sequence governed by an everywhere-irrational
family are governed, by the formal complete quotients. -/
theorem gamma_completeQuotients_of_irrational {F : C(gammaRemainder B, ℚ⸨X⸩)}
    {a : ℕ → ℝ} (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (j : ℕ) :
    ∃ Fj : C(gammaRemainder B, ℚ⸨X⸩),
      (∀ U, Fj U = gammaGaussIterValue B F j U) ∧
      GovGamma B Fj (fun n => realGaussIter j (a n)) := by
  induction j with
  | zero => exact ⟨F, fun _ => rfl, hgov⟩
  | succ j ih =>
    obtain ⟨Fj, hval, hgovj⟩ := ih
    have hnd : ∀ U, gammaFractValue B Fj U ≠ 0 := by
      intro U
      show fractFamilyValue (ContinuousMap.const ZHat (Fj U)) (gammaThreadOf B U) ≠ 0
      rw [hval U]
      exact fractFamilyValue_const_ne_zero _ (gammaGaussIterValue_not_isRat hirr j U)
    obtain ⟨_, Fg, _, hFgval, _, hFg⟩ := gamma_gauss_step hgovj hnd
    refine ⟨Fg, fun U => ?_, ?_⟩
    · rw [hFgval U]
      show (fractFamilyValue (ContinuousMap.const ZHat (Fj U)) (gammaThreadOf B U))⁻¹ =
        gammaGaussIterValue B F (j + 1) U
      rw [hval U]
      exact (Function.iterate_succ_apply' (gaussAt (gammaThreadOf B U)) j (F U)).symm
    · have hfun : (fun n => realGaussIter (j + 1) (a n)) =
          realGaussSeq (fun n => realGaussIter j (a n)) := by
        funext n
        show realGaussIter (j + 1) (a n) = (Int.fract (realGaussIter j (a n)))⁻¹
        rw [realGaussIter_succ, realGauss_gauss_eq]
      rw [hfun]
      exact hFg

/-- **Partial quotients (irrational case).**  Let `F` govern `a`, with `F U`
irrational at every regime.  Then for every `j` the `j`-th complete quotients and
the `j`-th partial quotients of `a` are continuously governed, and any family
governing them takes, at every regime `U`, the value of the `j`-th formal complete
quotient, respectively of its corrected formal floor, read along the thread of `U`. -/
theorem gamma_partialQuotients_of_irrational {F : C(gammaRemainder B, ℚ⸨X⸩)}
    {a : ℕ → ℝ} (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (j : ℕ) :
    (fun n => realGaussIter j (a n)) ∈ SGovGamma B ∧
    (∀ G : C(gammaRemainder B, ℚ⸨X⸩), GovGamma B G (fun n => realGaussIter j (a n)) →
      ∀ U, G U = gammaGaussIterValue B F j U) ∧
    (fun n => realPQ j (a n)) ∈ SGovGamma B ∧
    (∀ P : C(gammaRemainder B, ℚ⸨X⸩), GovGamma B P (fun n => realPQ j (a n)) →
      ∀ U, P U = gammaPQValue B F j U) := by
  obtain ⟨Fj, hval, hgovj⟩ := gamma_completeQuotients_of_irrational hgov hirr j
  have hnd : ∀ U, gammaFractValue B Fj U ≠ 0 := by
    intro U
    show fractFamilyValue (ContinuousMap.const ZHat (Fj U)) (gammaThreadOf B U) ≠ 0
    rw [hval U]
    exact fractFamilyValue_const_ne_zero _ (gammaGaussIterValue_not_isRat hirr j U)
  obtain ⟨Ffl, _, hFflval, _, hFfl, _⟩ := gamma_gauss_step hgovj hnd
  have hFfl' : GovGamma B Ffl (fun n => realPQ j (a n)) := hFfl
  refine ⟨⟨Fj, hgovj⟩, fun G hG U => ?_, ⟨Ffl, hFfl'⟩, fun P hP U => ?_⟩
  · rw [govGamma_unique B hG hgovj, hval U]
  · rw [govGamma_unique B hP hFfl', hFflval U]
    exact congrArg (floorAt (gammaThreadOf B U)) (hval U)

end Gamma

end QPCF
