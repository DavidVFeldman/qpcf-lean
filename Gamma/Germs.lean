import Gamma.Forward
import Forward.Part3Germs

/-! # γ₂: parametrized admissible germs -/

namespace QPCF.Gamma

open Filter Topology
open scoped BigOperators LaurentSeries
set_option autoImplicit false

variable (B : GoverningStructure)

/-- The rational expansion attached to an arm-B witness. -/
noncomputable def gammaArmBGerm (P Q : Polynomial ℚ) : ℚ⸨X⸩ :=
  QPCF.polyExpansion P * (QPCF.polyExpansion Q)⁻¹

/-- An arbitrary-witness admissible germ.  The arm-A clause is deliberately
existential in the resulting germ, so no hidden choice of finite-depth witnesses
enters the interface. -/
def GammaAdmissibleGerm (a : ℕ → ℝ) (U : gammaRemainder B) (g : ℚ⸨X⸩) : Prop :=
  (∃ (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
      (hflat : ∀ k : ℕ, ∃ S : BSet B, U.1.Mem S ∧
        ∀ᶠ n in atTop, n ∈ S.1 → Q.eval (n : ℚ) ≠ 0 ∧
          |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
            ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-(k : ℤ))),
      g = gammaArmBGerm P Q) ∨
  (∃ (hA : ∀ m, ArmAGamma B a U m) (hC : CondCGamma B a U),
      GovAtGamma B U g a)

/-- Every arbitrary admissible germ governs at its ultrafilter. -/
theorem gamma_admissible_germ_governs
    (a : ℕ → ℝ) (U : gammaRemainder B) (g : ℚ⸨X⸩)
    (hg : GammaAdmissibleGerm B a U g) : GovAtGamma B U g a := by
  rcases hg with ⟨P, Q, hQ, hflat, rfl⟩ | ⟨hA, hC, hg⟩
  · exact gamma2_engine_armB_germ B a U P Q hQ hflat
  · exact hg

/-- A selected admissible germ for every resolved ultrafilter. -/
noncomputable def gammaGermValue (a : ℕ → ℝ) (U : gammaRemainder B)
    (h : ResolvedGamma B a U) : ℚ⸨X⸩ := by
  classical
  exact if hB : ArmBGamma B a U then
    gammaArmBGerm (Classical.choose hB)
      (Classical.choose (Classical.choose_spec hB))
  else
    Classical.choose (gamma2_engine_armA_germ B a U (Or.resolve_left h hB).1
      (Or.resolve_left h hB).2)

/-- The selected germ is admissible. -/
theorem gammaGermValue_admissible (a : ℕ → ℝ) (U : gammaRemainder B)
    (h : ResolvedGamma B a U) :
    GammaAdmissibleGerm B a U (gammaGermValue B a U h) := by
  classical
  unfold gammaGermValue
  split_ifs with hB
  · left
    exact ⟨Classical.choose hB, Classical.choose (Classical.choose_spec hB),
      (Classical.choose_spec (Classical.choose_spec hB)).1,
      (Classical.choose_spec (Classical.choose_spec hB)).2, rfl⟩
  · right
    exact ⟨(Or.resolve_left h hB).1, (Or.resolve_left h hB).2,
      Classical.choose_spec (gamma2_engine_armA_germ B a U
        (Or.resolve_left h hB).1 (Or.resolve_left h hB).2)⟩

end QPCF.Gamma
