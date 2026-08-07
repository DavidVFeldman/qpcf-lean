import Beta.Germs
import Forward.Part3Family

/-!
# β₄: the coherence kernel and converse inclusion

The topology prelude identifies the Stone–Čech remainder as a compact closed
subspace and records the clopen-cover facts used by the finite-partition kernel.
-/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The free ultrafilters form a closed subset of the Stone space of all
ultrafilters on `ℕ`. -/
theorem remainder_set_isClosed :
    IsClosed {U : Ultrafilter ℕ | IsFree U} := by
  rw [← isOpen_compl_iff]
  have heq : {U : Ultrafilter ℕ | IsFree U}ᶜ =
      ⋃ n : ℕ, {U : Ultrafilter ℕ | U = pure n} := by
    ext U
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hnfree
      rcases Ultrafilter.le_cofinite_or_eq_pure U with hfree | hpure
      · exact False.elim (hnfree hfree)
      · exact hpure
    · rintro ⟨n, rfl⟩ hfree
      exact (isFree_iff_ne_pure (pure n)).mp hfree n rfl
  rw [heq]
  apply isOpen_iUnion
  intro n
  have hset : {U : Ultrafilter ℕ | U = pure n} =
      {U : Ultrafilter ℕ | ({n} : Set ℕ) ∈ U} := by
    ext U
    constructor
    · rintro rfl
      simp
    · intro hn
      exact Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr hn)
  rw [hset]
  exact ultrafilter_isOpen_basic {n}

/-- The corrected Stone–Čech remainder is compact in its subspace topology. -/
noncomputable instance remainderCompactSpace : CompactSpace Remainder :=
  isCompact_iff_compactSpace.mp remainder_set_isClosed.isCompact

/-- The basic clopen of free ultrafilters containing `S`. -/
def betaClopen (S : Set ℕ) : Set Remainder :=
  {U | S ∈ U.1}

/-- Basic membership sets are open in the remainder. -/
theorem betaClopen_isOpen (S : Set ℕ) : IsOpen (betaClopen S) := by
  exact (ultrafilter_isOpen_basic S).preimage continuous_subtype_val

/-- Basic membership sets are closed in the remainder. -/
theorem betaClopen_isClosed (S : Set ℕ) : IsClosed (betaClopen S) := by
  exact (ultrafilter_isClosed_basic S).preimage continuous_subtype_val

/-- An infinite subset of `ℕ` is contained in some free ultrafilter. -/
lemma exists_free_ultrafilter_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ U : Remainder, S ∈ U.1 := by
  letI : Infinite S := hS.to_subtype
  let V : Ultrafilter S := Filter.hyperfilter S
  let U0 : Ultrafilter ℕ := V.map Subtype.val
  have hfree : IsFree U0 := by
    intro T hT
    change T ∈ U0
    rw [show U0 = V.map Subtype.val from rfl, Ultrafilter.mem_map]
    apply Filter.mem_hyperfilter_of_finite_compl
    have hTc : Tᶜ.Finite := Filter.mem_cofinite.mp hT
    have heq : ((Subtype.val : S → ℕ) ⁻¹' T)ᶜ =
        (Subtype.val : S → ℕ) ⁻¹' Tᶜ := by ext; simp
    rw [heq]
    exact hTc.preimage Subtype.val_injective.injOn
  refine ⟨⟨U0, hfree⟩, ?_⟩
  change S ∈ U0
  rw [show U0 = V.map Subtype.val from rfl, Ultrafilter.mem_map]
  have hpre : (Subtype.val : S → ℕ) ⁻¹' S = Set.univ := by ext; simp
  rw [hpre]
  exact Filter.univ_mem

/-- If finitely many basic clopens cover the remainder, the union of their
underlying subsets of `ℕ` is cofinite. -/
theorem finite_betaClopen_cover_cofinite {ι : Type*} (s : Finset ι)
    (A : ι → Set ℕ)
    (hcover : (Set.univ : Set Remainder) ⊆ ⋃ i ∈ s, betaClopen (A i)) :
    (⋃ i ∈ s, A i) ∈ Filter.cofinite := by
  rw [Filter.mem_cofinite]
  by_contra hinf
  obtain ⟨U, hU⟩ := exists_free_ultrafilter_mem_of_infinite
    (Set.not_finite.mp hinf)
  have hUc : U ∈ ⋃ i ∈ s, betaClopen (A i) := hcover trivial
  simp only [Set.mem_iUnion, betaClopen] at hUc
  obtain ⟨i, hi, hAi⟩ := hUc
  have hUnion : A i ⊆ ⋃ j ∈ s, A j :=
    Set.subset_iUnion₂_of_subset i hi (Set.Subset.rfl)
  have hempty : A i ∩ (⋃ j ∈ s, A j)ᶜ = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_empty_iff_false, iff_false]
    intro hn
    exact hn.2 ⟨i, hi, hn.1⟩
  have hinter := Filter.inter_mem hAi hU
  rw [hempty] at hinter
  exact (Filter.NeBot.ne (f := (U.1 : Filter ℕ)) inferInstance)
    (Filter.empty_mem_iff_bot.mp hinter)

/-- Removing a finite set does not change membership in a free ultrafilter. -/
theorem diff_finite_mem_iff (U : Remainder) (A F : Set ℕ) (hF : F.Finite) :
    A \ F ∈ U.1 ↔ A ∈ U.1 := by
  constructor
  · exact fun h => Filter.mem_of_superset h Set.diff_subset
  · intro hA
    have hFc : Fᶜ ∈ U.1 := U.2 (Filter.mem_cofinite.mpr (by simpa))
    change A ∩ Fᶜ ∈ U.1
    exact Filter.inter_mem hA hFc

/-- The constant chosen from the selected germ's order-`K` governance. -/
noncomputable def betaGovConst (a : ℕ → ℝ) (U : Remainder)
    (hU : ResolvedU a U) (K : ℤ) : ℝ :=
  Classical.choose (beta_admissible_germ_governs a U (betaGermValue a U hU)
    (betaGermValue_admissible a U hU) K)

/-- The genuine order-`K` governance set supplied by the selected germ at `U`. -/
def betaGovSet (a : ℕ → ℝ) (U : Remainder)
    (hU : ResolvedU a U) (K : ℤ) : Set ℕ :=
  {n | 1 ≤ n ∧
    |a n - QPCF.pval (betaGermValue a U hU) K n| ≤
      betaGovConst a U hU K * (n : ℝ) ^ (-(K + 1))}

/-- The selected governance set belongs to its ultrafilter. -/
theorem betaGovSet_mem (a : ℕ → ℝ) (U : Remainder)
    (hU : ResolvedU a U) (K : ℤ) : betaGovSet a U hU K ∈ U.1 := by
  exact Classical.choose_spec
    (beta_admissible_germ_governs a U (betaGermValue a U hU)
      (betaGermValue_admissible a U hU) K)

/-
Separation on an infinite intersection of two genuine governance sets.
-/
theorem beta_coeff_eq_of_governance_intersection
    (a : ℕ → ℝ) (f g : ℚ⸨X⸩) (K : ℤ)
    (Sf Sg : Set ℕ) (hInf : (Sf ∩ Sg).Infinite)
    (Cf Cg : ℝ)
    (hf : ∀ n ∈ Sf,
      |a n - QPCF.pval f K n| ≤ Cf * (n : ℝ) ^ (-(K + 1)))
    (hg : ∀ n ∈ Sg,
      |a n - QPCF.pval g K n| ≤ Cg * (n : ℝ) ^ (-(K + 1))) :
    ∀ k : ℤ, k ≤ K → f.coeff k = g.coeff k := by
  convert QPCF.part3_coeff_eq_of_common_governance a f g ( Sf ∩ Sg ) _ K _ _ using 1;
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hnN⟩ := hInf.exists_gt N
    exact ⟨n, hnN.le, hn⟩
  · exact ⟨ Cf, Filter.Eventually.of_forall fun n hn => hf n hn.1 ⟩;
  · exact ⟨ Cg, Filter.Eventually.of_forall fun n hn => hg n hn.2 ⟩

/-
A selected witness clopen controls every arbitrary admissible germ at every
free ultrafilter which contains that witness set.
-/
theorem beta_witness_coherence
    (a : ℕ → ℝ) (ha : a ∈ SBeta) (U V : Remainder) (K : ℤ)
    (g : ℚ⸨X⸩) (hg : BetaAdmissibleGerm a V g)
    (hmem : betaGovSet a U (ha U) K ∈ V.1) :
    ∀ k : ℤ, k ≤ K → (betaGermValue a U (ha U)).coeff k = g.coeff k := by
  have := beta_admissible_germ_governs a V g hg K; (
  obtain ⟨ C, hC ⟩ := this; have := Filter.inter_mem hmem hC; simp_all +decide [ BetaAdmissibleGerm ] ;
  apply beta_coeff_eq_of_governance_intersection a (betaGermValue a U (ha U)) g K (betaGovSet a U (ha U) K) {n | 1 ≤ n ∧ |a n - QPCF.pval g K n| ≤ C * (n : ℝ) ^ (-(K + 1))} (by
  exact mem_infinite _ ( Filter.inter_mem hmem hC ) |> fun h => by simpa [ neg_add_eq_sub ] using h;) (betaGovConst a U (ha U) K) C (by
  exact fun n hn => hn.2 |> fun h => by simpa [ neg_add_eq_sub ] using h;) (by
  exact fun n hn => hn.2));

/-
Compactness extracts finitely many of the germs' own governance clopens;
their underlying governance sets have cofinite union.
-/
theorem beta_finite_governance_cover
    (a : ℕ → ℝ) (ha : a ∈ SBeta) (K : ℤ) :
    ∃ s : Finset Remainder,
      (Set.univ : Set Remainder) ⊆
        ⋃ U ∈ s, betaClopen (betaGovSet a U (ha U) K) ∧
      (⋃ U ∈ s, betaGovSet a U (ha U) K) ∈ Filter.cofinite := by
  have h_compact : IsCompact (Set.univ : Set Remainder) := by
    exact isCompact_univ;
  obtain ⟨ s, hs ⟩ := h_compact.elim_nhds_subcover ( fun U => betaClopen ( betaGovSet a U ( ha U ) K ) ) ( fun U _ => IsOpen.mem_nhds ( betaClopen_isOpen _ ) ( betaGovSet_mem a U ( ha U ) K ) );
  exact ⟨ s, hs.2, finite_betaClopen_cover_cofinite s _ hs.2 ⟩

/-- The per-cutoff coherence kernel.  The witness is a genuine governance set;
the universal quantifier makes the conclusion independent of all germ choices. -/
theorem beta_per_cutoff_kernel
    (a : ℕ → ℝ) (ha : a ∈ SBeta) (K : ℤ) :
    ∀ U : Remainder, ∃ S : Set ℕ, S ∈ U.1 ∧
      ∀ V : Remainder, S ∈ V.1 →
        ∀ g : ℚ⸨X⸩, BetaAdmissibleGerm a V g →
          ∀ k : ℤ, k ≤ K →
            (betaGermValue a U (ha U)).coeff k = g.coeff k := by
  intro U
  exact ⟨betaGovSet a U (ha U) K, betaGovSet_mem a U (ha U) K,
    fun V hV g hg => beta_witness_coherence a ha U V K g hg hV⟩

/-- The selected germ function attached to a β-resolved sequence. -/
noncomputable def betaGermFunction (a : ℕ → ℝ) (ha : a ∈ SBeta) :
    Remainder → ℚ⸨X⸩ :=
  fun U => betaGermValue a U (ha U)

/-
The selected germ function is continuous in the valued Laurent-series topology.
-/
theorem continuous_betaGermFunction (a : ℕ → ℝ) (ha : a ∈ SBeta) :
    Continuous (betaGermFunction a ha) := by
  apply QPCF.continuous_laurentSeries_of_eventually_coeff_eq_below;
  intro U K; obtain ⟨ S, hS₁, hS₂ ⟩ := beta_per_cutoff_kernel a ha K U; filter_upwards [ IsOpen.mem_nhds ( show IsOpen ( betaClopen S ) from betaClopen_isOpen S ) hS₁ ] with V hV; intro k hk; exact hS₂ V hV ( betaGermFunction a ha V ) ( betaGermValue_admissible a V ( ha V ) ) k ( by linarith ) |> Eq.symm;

/-- The continuous family of selected β-germ values. -/
noncomputable def betaContinuousFamily (a : ℕ → ℝ) (ha : a ∈ SBeta) :
    C(Remainder, ℚ⸨X⸩) :=
  ⟨betaGermFunction a ha, continuous_betaGermFunction a ha⟩

/-
The selected continuous family governs at every free ultrafilter.
-/
theorem betaContinuousFamily_governs (a : ℕ → ℝ) (ha : a ∈ SBeta) :
    GovBeta (betaContinuousFamily a ha) a := by
  intro U;
  convert beta_admissible_germ_governs a U ( betaGermValue a U ( ha U ) ) ( betaGermValue_admissible a U ( ha U ) ) using 1

/-- Theorem 5.1: every β-resolved sequence is governed by a continuous family. -/
theorem SBeta_subset_SgovBeta : SBeta ⊆ SGovBeta := by
  intro a ha
  exact ⟨betaContinuousFamily a ha, betaContinuousFamily_governs a ha⟩

end QPCF.Beta
