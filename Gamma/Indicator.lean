import Gamma.Dictionary

/-! # Indicator sequences

For `S ∈ B` the indicator sequence `1_S` lies in the resolution space `S(B)`, its
governing family is the indicator `1_Ŝ` of the basic clopen `Ŝ ⊆ X_B`
(`SGammaPhi_indSeq`), every idempotent of `A_B = S(B)/ker Φ` is the class of some
`1_S` (`idempotent_eq_indClass`), and two classes `[1_S]`, `[1_T]` agree exactly when
`S` and `T` differ by a finite set (`indClass_eq_iff`).
-/

namespace QPCF.Gamma

open Filter Topology
open scoped LaurentSeries BigOperators
open Classical

set_option autoImplicit false

variable (B : GoverningStructure)

/-- The indicator sequence `1_S`. -/
noncomputable def indSeq (S : Set ℕ) : ℕ → ℝ := fun n => if n ∈ S then 1 else 0

variable {B}

/-- Governance at a regime depends only on the values on a set of the regime. -/
theorem govAtGamma_congr {U : gammaRemainder B} {g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (h : GovAtGamma B U g b) (T : BSet B) (hT : U.1.Mem T)
    (hab : ∀ n ∈ T.1, a n = b n) : GovAtGamma B U g a := by
  intro N
  obtain ⟨C, S, hS, hb⟩ := h N
  refine ⟨C, ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩, U.1.inter_mem hS hT, ?_⟩
  intro n hn hn1
  rw [hab n hn.2]
  exact hb n hn.1 hn1

variable (B)

/-- **`1_S` is governed by the indicator of `Ŝ`.** -/
theorem govGamma_indSeq (S : BSet B) : GovGamma B (basicInd B S) (indSeq S.1) := by
  intro U
  by_cases hU : U.1.Mem S
  · have h1 : GovAtGamma B U ((1 : C(gammaRemainder B, ℚ⸨X⸩)) U) (fun _ => (1 : ℝ)) :=
      GovGamma.one B U
    have hv : basicInd B S U = 1 := by rw [basicInd_apply, if_pos hU]
    rw [hv]
    refine govAtGamma_congr h1 S hU (fun n hn => ?_)
    simp [indSeq, hn]
  · have hc : U.1.Mem ⟨S.1ᶜ, B.compl_mem S.2⟩ := (U.1.decisive S).resolve_left hU
    have h0 : GovAtGamma B U ((0 : C(gammaRemainder B, ℚ⸨X⸩)) U) (fun _ => (0 : ℝ)) :=
      GovGamma.zero B U
    have hv : basicInd B S U = 0 := by rw [basicInd_apply, if_neg hU]
    rw [hv]
    refine govAtGamma_congr h0 _ hc (fun n hn => ?_)
    have hn' : n ∉ S.1 := hn
    simp [indSeq, hn']

/-- **`1_S` lies in the resolution space `S(B)`.** -/
theorem indSeq_mem_SGamma (S : BSet B) : indSeq S.1 ∈ SGamma B := by
  rw [SGamma_eq_SGovGamma]
  exact ⟨basicInd B S, govGamma_indSeq B S⟩

/-- `1_S` as an element of the ring `S(B)`. -/
noncomputable def indElem (S : BSet B) : SGammaSubring B :=
  ⟨indSeq S.1, indSeq_mem_SGamma B S⟩

/-- **The governing family of `1_S` is `1_Ŝ`.** -/
theorem SGammaPhi_indSeq (S : BSet B) : SGammaPhi B (indElem B S) = basicInd B S := by
  show gammaFamily B ((SGammaSubring_equiv_SgovGammaSubring B) (indElem B S)) = basicInd B S
  rw [gammaFamily_eq_iff]
  exact govGamma_indSeq B S

/-- The class `[1_S] ∈ A_B`. -/
noncomputable def indClass (S : BSet B) : SGammaSubring B ⧸ RingHom.ker (SGammaPhi B) :=
  Ideal.Quotient.mk _ (indElem B S)

theorem theorem_gamma_indClass (S : BSet B) :
    theorem_gamma B (indClass B S) = basicInd B S := by
  show (RingHom.quotientKerEquivOfSurjective _) (Ideal.Quotient.mk _ (indElem B S)) =
    basicInd B S
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact SGammaPhi_indSeq B S

/-- `[1_S]` is idempotent. -/
theorem indClass_isIdempotentElem (S : BSet B) : IsIdempotentElem (indClass B S) := by
  have h := basicInd_isIdempotentElem B S
  rw [← theorem_gamma_indClass B S] at h
  have : theorem_gamma B (indClass B S * indClass B S) = theorem_gamma B (indClass B S) := by
    rw [map_mul]; exact h
  exact (theorem_gamma B).injective this

/-- **Every idempotent of `A_B` is the class of an indicator sequence.** -/
theorem idempotent_eq_indClass (e : SGammaSubring B ⧸ RingHom.ker (SGammaPhi B))
    (he : IsIdempotentElem e) : ∃ S : BSet B, e = indClass B S := by
  have he' : IsIdempotentElem (theorem_gamma B e) := by
    show theorem_gamma B e * theorem_gamma B e = theorem_gamma B e
    rw [← map_mul, he.eq]
  obtain ⟨S, hS⟩ := (isIdempotentElem_iff B _).mp he'
  refine ⟨S, (theorem_gamma B).injective ?_⟩
  rw [hS, theorem_gamma_indClass]

/-- **`[1_S] = [1_T]` iff `S` and `T` differ by a finite set.** -/
theorem indClass_eq_iff (S T : BSet B) :
    indClass B S = indClass B T ↔ (symmDiff S.1 T.1).Finite := by
  rw [← basicInd_eq_iff, ← theorem_gamma_indClass, ← theorem_gamma_indClass]
  exact (theorem_gamma B).injective.eq_iff.symm

end QPCF.Gamma
