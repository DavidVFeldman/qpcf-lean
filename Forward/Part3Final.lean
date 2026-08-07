import Forward.Part3Family

/-!
# Analytic layer, Part 3 slice C: finite-subcover glue and final transport

This file proves the converse inclusion by gluing the threadwise germ estimates over
compact `ZHat`, then records the resulting space equality and the transported
continued-fraction-space isomorphism.
-/

namespace QPCF

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter Topology
open scoped BigOperators LaurentSeries

/-
Theorem 4.1: every sequence satisfying the corrected continued-fraction
condition is governed by its coherent continuous family.
-/
theorem correctedDef32TR'_mem_govGenSubring (a : ℕ → ℝ)
    (ha : CorrectedDef32TR' a) : a ∈ govGenSubring := by
  have := @part3_continuous_family a ha;
  -- We'll use the fact that if the condition holds for all threads, then it holds for the entire space.
  have h_gov : ∀ t : ZHat, GovAt t (F_a a ha t) a := by
    intro t;
    convert part3_admissible_germ_governs a t ( F_a a ha t ) ( F_a_admissible a ha t ) using 1;
  obtain ⟨ F, hF ⟩ := this;
  refine' ⟨ F, fun N => _ ⟩;
  -- For each thread t, obtain governance level Mg t and constant C t from part3_admissible_germ_governs applied to F_a_admissible at t and order N, and coherence level L t from part3_germ_coherence at cutoff N+1.
  have h_gov_t : ∀ t : ZHat, ∃ Mg : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t Mg → |a n - pval (F t) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    exact fun t => by simpa only [ hF ] using h_gov t N;
  choose Mg C hC using h_gov_t;
  -- Let M t = max Mg L.
  have hM : ∀ t : ZHat, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M → |a n - pval (F t) N n| ≤ C t * (n : ℝ) ^ (-(N + 1)) ∧ ∀ k : ℤ, k ≤ N → (F t).coeff k = (F (ZHat.ofNat n)).coeff k := by
    intro t
    obtain ⟨Λ, hΛ⟩ := part3_germ_coherence a ha t (N + 1);
    use max (Mg t) Λ;
    filter_upwards [ hC t ] with n hn hn';
    refine' ⟨ hn _, _ ⟩;
    · exact ThreadClass.antitone t ( le_max_left _ _ ) hn';
    · intro k hk;
      rw [ hF, hF ];
      exact hΛ ( ZHat.ofNat n ) ( by simpa using ThreadClass.antitone t ( le_max_right ( Mg t ) Λ ) hn' ) _ ( F_a_admissible a ha ( ZHat.ofNat n ) ) k ( by linarith );
  choose M hM using hM;
  -- The open M(t)-cylinders cover compact ZHat; use isCompact_univ.elim_finite_subcover as in coeff_uniform_level in Forward.Reduction to get finite centers s.
  obtain ⟨s, hs⟩ : ∃ s : Finset ZHat, ⋃ t ∈ s, {z : ZHat | ZHat.proj (M t) z = ZHat.proj (M t) t} = Set.univ := by
    have h_compact : IsCompact (Set.univ : Set ZHat) := by
      exact isCompact_univ;
    have := h_compact.elim_nhds_subcover;
    specialize this (fun t => {z : ZHat | ZHat.proj (M t) z = ZHat.proj (M t) t}) (by
    exact fun t _ => ZHat.cylinder_mem_nhds t ( M t ));
    exact ⟨ this.choose, Set.Subset.antisymm ( Set.subset_univ _ ) this.choose_spec.2 ⟩;
  -- For each center t in s, retain C and eventual threshold; combine finitely many eventual statements using Finset and choose max/sum of constants.
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ t ∈ s, ∀ n ≥ T, n ∈ ThreadClass t (M t) → |a n - pval (F t) N n| ≤ C t * (n : ℝ) ^ (-(N + 1)) ∧ ∀ k : ℤ, k ≤ N → (F t).coeff k = (F (ZHat.ofNat n)).coeff k := by
    choose! T hT using fun t => Filter.eventually_atTop.mp ( hM t );
    exact ⟨ Finset.sup s T, fun t ht n hn hn' => hT t n ( le_trans ( Finset.le_sup ht ) hn ) hn' ⟩;
  refine' ⟨ ∑ t ∈ s, |C t|, _ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop T ] with n hn;
  obtain ⟨ t, ht ⟩ := Set.mem_iUnion₂.mp ( hs.symm ▸ Set.mem_univ ( ZHat.ofNat n ) );
  have := hT t ht.1 n hn ht.2;
  rw [ pval_congr ( fun k hk => this.2 k hk ) ] at this;
  exact le_trans this.1 ( mul_le_mul_of_nonneg_right ( Finset.single_le_sum ( fun t _ => abs_nonneg ( C t ) ) ht.1 |> le_trans ( le_abs_self _ ) ) ( by positivity ) )

/-- Theorem 5.1: the corrected continued-fraction space is exactly the
governance subring. -/
theorem SCF_TR'_eq_govGenSubring :
    SCF_TR' = (govGenSubring : Set (ℕ → ℝ)) := by
  exact Set.Subset.antisymm (fun a ha => correctedDef32TR'_mem_govGenSubring a ha)
    govGenSubring_subset_SCF_TR'

/-- The governance subring copied onto the literal carrier `SCF_TR'`. -/
noncomputable def SCFSubringTR : Subring (ℕ → ℝ) :=
  govGenSubring.copy SCF_TR' SCF_TR'_eq_govGenSubring

/-
The copied continued-fraction subring and governance subring have the same elements.
-/
theorem SCFSubringTR_le_govGenSubring : SCFSubringTR ≤ govGenSubring := by
  exact fun x hx => by simpa using correctedDef32TR'_mem_govGenSubring x ( by simpa using hx ) ;

theorem govGenSubring_le_SCFSubringTR : govGenSubring ≤ SCFSubringTR := by
  -- By definition of `SCF_TR'`, we know that every element of the government-generalized subring is also in `SCF_TR'`.
  apply govGenSubring_subset_SCF_TR'

/-
The copy equivalence from the continued-fraction subring to the governance subring.
-/
noncomputable def SCFSubringTR_equiv_govGenSubring :
    SCFSubringTR ≃+* govGenSubring :=
  RingEquiv.ofBijective (Subring.inclusion SCFSubringTR_le_govGenSubring) (by
    refine' ⟨ fun a b h => _, fun b => _ ⟩;
    · exact Subtype.ext ( by simpa using congr_arg Subtype.val h );
    · exact ⟨ ⟨ b.1, govGenSubring_le_SCFSubringTR b.2 ⟩, rfl ⟩)

/-- The governing-family homomorphism with the literal continued-fraction
subring as domain. -/
noncomputable def SCF_TR'_Phi : SCFSubringTR →+* C(ZHat, ℚ⸨X⸩) :=
  govGenPhi.comp SCFSubringTR_equiv_govGenSubring.toRingHom

/-
Theorem 5.2: the governing isomorphism transported to the copied subring
whose carrier is definitionally the corrected continued-fraction space.
-/
noncomputable def theorem_4_4_TR :
    (SCFSubringTR ⧸ RingHom.ker SCF_TR'_Phi) ≃+* C(ZHat, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective
    (govGenPhi_surjective.comp SCFSubringTR_equiv_govGenSubring.surjective)

end QPCF