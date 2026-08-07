import Gamma.Instances
import Forward.Part3Final

/-! # γ₄ audit: headline endpoint-identification declarations and their axioms.

Exercises the γ₄ deliverables and prints their axiom dependencies.  All must
report `[propext, Classical.choice, Quot.sound]`. -/

namespace QPCF.Gamma

-- The bottom endpoint homeomorphism, its explicit inverse, and both inverse laws.
noncomputable example : gammaRemainder EP ≃ₜ QPCF.ZHat := gammaEP_homeo
example (t : QPCF.ZHat) : gammaThreadOf EP (gammaUltrafilterOfThread t) = t :=
  gammaThreadOf_gammaUltrafilterOfThread t
example (U : gammaRemainder EP) : gammaUltrafilterOfThread (gammaThreadOf EP U) = U :=
  gammaUltrafilterOfThread_gammaThreadOf U

-- The three headline identifications and the functoriality/threadOf corollary.
example : SGamma EP = QPCF.SCF_TR' := SGamma_EP_eq_SCF
example : SGamma (⊤ : GoverningStructure) = QPCF.Beta.SBeta := SGamma_top_eq_SBeta
example (U : gammaRemainder (⊤ : GoverningStructure)) :
    gammaEP_homeo (gammaRestrict (fun S _ => mem_top S) U) =
      QPCF.Beta.threadOf (gammaTop_homeo U) :=
  gammaRestrict_EP_top_identifies_threadOf U

end QPCF.Gamma

-- Inherited certified endpoints (re-derived, never edited).
#print axioms QPCF.Gamma.theorem_gamma
#print axioms QPCF.Beta.SBeta_eq_SgovBeta
#print axioms QPCF.theorem_4_4_TR
-- γ₄ headline deliverables.
#print axioms QPCF.Gamma.gammaEP_homeo
#print axioms QPCF.Gamma.SGamma_EP_eq_SCF
#print axioms QPCF.Gamma.SGamma_top_eq_SBeta
#print axioms QPCF.Gamma.gammaRestrict_EP_top_identifies_threadOf
