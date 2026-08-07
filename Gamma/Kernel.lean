import Gamma.Germs
import Forward.Part3Family

/-! # γ₃a: parametrized coherence kernel

The compactness and basic-clopen infrastructure is imported from `Gamma.Structure`.
The finite governance cover below uses `BSet` witnesses.  Its disjoint refinements
remain in the governing structure precisely because it is Boolean-closed
(`GoverningStructure.inter_mem` and `GoverningStructure.compl_mem`).
-/

namespace QPCF.Gamma

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 800000

variable (B : GoverningStructure)

/-- The constant supplied by order-`K` governance of the selected germ. -/
noncomputable def gammaGovConst (a : ℕ → ℝ) (U : gammaRemainder B)
    (hU : ResolvedGamma B a U) (K : ℤ) : ℝ :=
  Classical.choose (gamma_admissible_germ_governs B a U
    (gammaGermValue B a U hU) (gammaGermValue_admissible B a U hU) K)

/-- The witness `BSet` supplied by order-`K` governance of the selected germ. -/
noncomputable def gammaGovSet (a : ℕ → ℝ) (U : gammaRemainder B)
    (hU : ResolvedGamma B a U) (K : ℤ) : BSet B :=
  Classical.choose (Classical.choose_spec (gamma_admissible_germ_governs B a U
    (gammaGermValue B a U hU) (gammaGermValue_admissible B a U hU) K))

/-- The selected governance witness belongs to its ultrafilter. -/
theorem gammaGovSet_mem (a : ℕ → ℝ) (U : gammaRemainder B)
    (hU : ResolvedGamma B a U) (K : ℤ) :
    U.1.Mem (gammaGovSet B a U hU K) := by
  exact (Classical.choose_spec (Classical.choose_spec (gamma_admissible_germ_governs B a U
    (gammaGermValue B a U hU) (gammaGermValue_admissible B a U hU) K))).1

/-- The selected governance witness has its asserted order bound. -/
theorem gammaGovSet_bound (a : ℕ → ℝ) (U : gammaRemainder B)
    (hU : ResolvedGamma B a U) (K : ℤ) :
    ∀ n ∈ (gammaGovSet B a U hU K).1, 1 ≤ n →
      |a n - QPCF.pval (gammaGermValue B a U hU) K n| ≤
        gammaGovConst B a U hU K * (n : ℝ) ^ (-(K + 1)) := by
  have hs := (gamma_admissible_germ_governs B a U (gammaGermValue B a U hU) (gammaGermValue_admissible B a U hU) K).choose_spec.choose_spec
  exact hs.2

/-- Separation on an infinite intersection of two genuine governance sets. -/
theorem gamma_coeff_eq_of_governance_intersection
    (a : ℕ → ℝ) (f g : ℚ⸨X⸩) (K : ℤ)
    (Sf Sg : Set ℕ) (hInf : (Sf ∩ Sg).Infinite)
    (Cf Cg : ℝ)
    (hf : ∀ n ∈ Sf, 1 ≤ n →
      |a n - QPCF.pval f K n| ≤ Cf * (n : ℝ) ^ (-(K + 1)))
    (hg : ∀ n ∈ Sg, 1 ≤ n →
      |a n - QPCF.pval g K n| ≤ Cg * (n : ℝ) ^ (-(K + 1))) :
    ∀ k : ℤ, k ≤ K → f.coeff k = g.coeff k := by
  apply part3_coeff_eq_of_common_governance a f g (Sf ∩ Sg)
  · rw [Filter.frequently_atTop]
    intro n
    rcases hInf.exists_gt n with ⟨ m, hm₁, hm₂ ⟩
    exact ⟨ m, hm₂.le, hm₁ ⟩
  · use Cf
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn hSn
    exact hf n hSn.1 hn
  · use Cg
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn hSn
    exact hg n hSn.2 hn

/-- A selected witness controls every admissible germ at every ultrafilter
containing that witness. -/
theorem gamma_witness_coherence
    (a : ℕ → ℝ) (ha : a ∈ SGamma B)
    (U V : gammaRemainder B) (K : ℤ)
    (g : ℚ⸨X⸩) (hg : GammaAdmissibleGerm B a V g)
    (hmem : V.1.Mem (gammaGovSet B a U (ha U) K)) :
    ∀ k : ℤ, k ≤ K → (gammaGermValue B a U (ha U)).coeff k = g.coeff k := by
  -- The germ at U is admissible
  have haU : ResolvedGamma B a U := ha U
  have hgU : GammaAdmissibleGerm B a U (gammaGermValue B a U haU) := gammaGermValue_admissible B a U haU
  -- The germ at V is admissible, hence governs at V
  have hgV : GovAtGamma B V g a := gamma_admissible_germ_governs B a V g hg
  -- Get the governance set for g at order K from GovAtGamma
  obtain ⟨Cg, Sg, hSg_mem, hg_bound⟩ := hgV K
  -- The governance set for U is in V by hypothesis
  have hU_mem : V.1.Mem (gammaGovSet B a U haU K) := hmem
  -- The governance set for V is in V by construction
  have hV_mem : V.1.Mem (gammaGovSet B a V (ha V) K) := gammaGovSet_mem B a V (ha V) K
  -- Use gammaGovSet_bound to get the bound for U's governance set
  have hU_bound : ∀ n ∈ (gammaGovSet B a U haU K).1, 1 ≤ n →
    |a n - QPCF.pval (gammaGermValue B a U haU) K n| ≤
      gammaGovConst B a U haU K * (n : ℝ) ^ (-(K + 1)) :=
    gammaGovSet_bound B a U haU K
  -- The intersection of two sets in an ultrafilter is in the ultrafilter
  have hInter_mem : V.1.Mem ⟨(gammaGovSet B a U haU K).1 ∩ Sg.1, B.inter_mem (gammaGovSet B a U haU K).2 Sg.2⟩ :=
    V.1.inter_mem hU_mem hSg_mem
  -- Since V is a free ultrafilter, any set in it is infinite
  have hInter_inf : ((gammaGovSet B a U haU K).1 ∩ Sg.1).Infinite := by
    by_contra hFin
    push_neg at hFin
    -- If the intersection is finite, its complement is cofinite, hence in V by IsFree
    have hFin' : (((gammaGovSet B a U haU K).1 ∩ Sg.1)ᶜ)ᶜ.Finite := by simp; exact hFin
    have hCompl_mem : V.1.Mem ⟨((gammaGovSet B a U haU K).1 ∩ Sg.1)ᶜ, B.compl_mem (B.inter_mem (gammaGovSet B a U haU K).2 Sg.2)⟩ := V.2 _ hFin'
    have hEmpty_mem := V.1.inter_mem hInter_mem hCompl_mem
    simp [Set.inter_compl_self] at hEmpty_mem
    exact V.1.empty_not_mem hEmpty_mem
  exact gamma_coeff_eq_of_governance_intersection a (gammaGermValue B a U haU) g K
    (gammaGovSet B a U haU K).1 Sg.1 hInter_inf
    (gammaGovConst B a U haU K) Cg hU_bound hg_bound

/-- Compactness extracts finitely many governance witnesses and their underlying
sets have cofinite union. -/
theorem gamma_finite_governance_cover
    (a : ℕ → ℝ) (ha : a ∈ SGamma B) (K : ℤ) :
    ∃ s : Finset (gammaRemainder B),
      (Set.univ : Set (gammaRemainder B)) ⊆
        ⋃ U ∈ s, basicClopen B (gammaGovSet B a U (ha U) K) ∧
      (⋃ U ∈ s, (gammaGovSet B a U (ha U) K).1)ᶜ.Finite := by
  -- The basic clopens form an open cover of the compact space
  have hcover : Set.univ ⊆ ⋃ U : gammaRemainder B, basicClopen B (gammaGovSet B a U (ha U) K) := by
    intro x _
    simp [basicClopen]
    exact ⟨x, gammaGovSet_mem B a x (ha x) K⟩
  -- Use compactness to extract a finite subcover
  have hopen : ∀ U : gammaRemainder B, IsOpen (basicClopen B (gammaGovSet B a U (ha U) K)) :=
    fun U => (basicClopen_isClopen B (gammaGovSet B a U (ha U) K)).2
  -- Use compactness of gammaRemainder B
  have hcompact : IsCompact (Set.univ : Set (gammaRemainder B)) := isCompact_univ
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover (fun U => basicClopen B (gammaGovSet B a U (ha U) K)) hopen hcover
  use t
  exact ⟨ht, cofinite_union_of_basicClopen_cover B t (fun U => gammaGovSet B a U (ha U) K) ht⟩

/-- The per-cutoff coherence kernel, preserving quantification over every
arbitrary admissible germ. -/
theorem gamma_per_cutoff_kernel
    (a : ℕ → ℝ) (ha : a ∈ SGamma B) (K : ℤ) :
    ∀ U : gammaRemainder B, ∃ S : BSet B, U.1.Mem S ∧
      ∀ V : gammaRemainder B, V.1.Mem S →
        ∀ g : ℚ⸨X⸩, GammaAdmissibleGerm B a V g →
          ∀ k : ℤ, k ≤ K →
            (gammaGermValue B a U (ha U)).coeff k = g.coeff k := by
  intro U
  use gammaGovSet B a U (ha U) K
  refine ⟨gammaGovSet_mem B a U (ha U) K, ?_⟩
  intro V hV g hg k hk
  exact gamma_witness_coherence B a ha U V K g hg hV k hk

/-- The selected germ function attached to a γ-resolved sequence. -/
noncomputable def gammaGermFunction (a : ℕ → ℝ) (ha : a ∈ SGamma B) :
    gammaRemainder B → ℚ⸨X⸩ := fun U => gammaGermValue B a U (ha U)

/-- The selected germ function is continuous. -/
theorem continuous_gammaGermFunction (a : ℕ → ℝ) (ha : a ∈ SGamma B) :
    Continuous (gammaGermFunction B a ha) := by
  -- The topology on LaurentSeries is the product topology with discrete coefficients
  -- A function into LaurentSeries is continuous iff each coefficient function is continuous
  refine continuous_laurentSeries_of_eventually_coeff_eq_below _ ?_
  intro U K
  obtain ⟨S, hSU, hS⟩ := gamma_per_cutoff_kernel B a ha K U
  filter_upwards [IsOpen.mem_nhds (basicClopen_isClopen B S).isOpen hSU] with V hV
  intro k hk
  exact Eq.symm (hS V hV (gammaGermValue B a V (ha V)) (gammaGermValue_admissible B a V (ha V)) k (le_of_lt hk))

/-- The continuous family of selected γ-germ values. -/
noncomputable def gammaContinuousFamily (a : ℕ → ℝ) (ha : a ∈ SGamma B) :
    C(gammaRemainder B, ℚ⸨X⸩) :=
  ⟨gammaGermFunction B a ha, continuous_gammaGermFunction B a ha⟩

/-- The selected continuous family governs at every free `B`-ultrafilter. -/
theorem gammaContinuousFamily_governs (a : ℕ → ℝ) (ha : a ∈ SGamma B) :
    GovGamma B (gammaContinuousFamily B a ha) a := by
  intro U
  refine fun N => ⟨gammaGovConst B a U (ha U) N, gammaGovSet B a U (ha U) N, gammaGovSet_mem B a U (ha U) N, ?_⟩
  simp only [gammaContinuousFamily]
  exact gammaGovSet_bound B a U (ha U) N

/-- Every γ-resolved sequence is governed by a continuous family. -/
theorem SGamma_subset_SGovGamma : SGamma B ⊆ SGovGamma B := by
  intro a ha
  exact ⟨gammaContinuousFamily B a ha, gammaContinuousFamily_governs B a ha⟩

end QPCF.Gamma
