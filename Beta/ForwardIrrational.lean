import Beta.Definitions

/-!
# β₁ irrational forward interface

This file constructs the profinite thread selected by a free ultrafilter and proves
finite-order on-set governance.  These are the interfaces needed to reuse the certified
irrational branch construction over the Stone–Čech remainder.
-/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false

/-- The residue class modulo `M!` selected by `U`. -/
noncomputable def selectedResidue (U : Remainder) (M : ℕ) : ZMod M.factorial :=
  Classical.choose (existsUnique_mem_finitePartition U Finset.univ
    (fun r : ZMod M.factorial => {n : ℕ | (n : ZMod M.factorial) = r})
    (by
      intro i hi j hj hij
      simp only [Set.disjoint_left]
      intro n hni hnj
      exact hij (hni.symm.trans hnj))
    (by
      convert Filter.univ_mem
      ext n
      simp))

lemma selectedResidue_mem (U : Remainder) (M : ℕ) :
    {n : ℕ | (n : ZMod M.factorial) = selectedResidue U M} ∈ U.1 := by
  have := Classical.choose_spec ( existsUnique_mem_finitePartition U Finset.univ ( fun r : ZMod M.factorial => { n : ℕ | ( n : ZMod M.factorial ) = r } ) ( by
    exact fun x _ y _ hxy => Set.disjoint_left.mpr fun n hn hn' => hxy <| hn.symm.trans hn' ) ( by
    simp +decide [ Set.compl_def ] ) );
  convert this.1.2 using 1

lemma selectedResidue_unique (U : Remainder) (M : ℕ) (r : ZMod M.factorial)
    (hr : {n : ℕ | (n : ZMod M.factorial) = r} ∈ U.1) :
    r = selectedResidue U M := by
  obtain ⟨ s, hs ⟩ := existsUnique_mem_finitePartition U Finset.univ ( fun r : ZMod M.factorial => { n : ℕ | ( n : ZMod M.factorial ) = r } ) ( by
    exact fun x _ y _ hxy => Set.disjoint_left.mpr fun n hn hn' => hxy <| hn.symm.trans hn' ) ( by
    simp +decide [ Set.compl_def ] );
  convert hs.2 r ⟨ Finset.mem_univ _, hr ⟩ |> Eq.trans <| hs.2 ( selectedResidue U M ) ⟨ Finset.mem_univ _, selectedResidue_mem U M ⟩ |> Eq.symm using 1

/-- The profinite integer selected levelwise by a free ultrafilter. -/
noncomputable def threadOf (U : Remainder) : ZHat := by
  refine ⟨fun M => selectedResidue U M, ?_⟩
  intro M
  apply selectedResidue_unique U M
  apply Filter.mem_of_superset (selectedResidue_mem U (M + 1))
  intro n hn
  simpa [QPCF.transZMF] using congr_arg (QPCF.transZMF M) hn

/-
Every factorial residue class of the selected thread belongs to its ultrafilter.
-/
theorem threadClass_threadOf_mem (U : Remainder) (M : ℕ) :
    QPCF.ThreadClass (threadOf U) M ∈ U.1 := by
  exact selectedResidue_mem U M

/-
The selected-thread projection is continuous.
-/
theorem continuous_threadOf : Continuous threadOf := by
  refine' Continuous.subtype_mk _ _;
  refine' continuous_pi fun M => _;
  -- The selectedResidue function is locally constant, hence continuous.
  have h_locally_const : ∀ U : Remainder, ∃ A : Set ℕ, A ∈ U.1 ∧ ∀ V : Remainder, A ∈ V.1 → selectedResidue V M = selectedResidue U M := by
    intro U
    use {n : ℕ | (n : ZMod M.factorial) = selectedResidue U M};
    exact ⟨ selectedResidue_mem U M, fun V hV => selectedResidue_unique V M _ hV ▸ rfl ⟩;
  refine' continuous_def.mpr _;
  intro s hs
  have h_preimage : ∀ U : Remainder, selectedResidue U M ∈ s → ∃ A : Set ℕ, A ∈ U.1 ∧ ∀ V : Remainder, A ∈ V.1 → selectedResidue V M ∈ s := by
    exact fun U hU => by obtain ⟨ A, hA₁, hA₂ ⟩ := h_locally_const U; exact ⟨ A, hA₁, fun V hV => hA₂ V hV ▸ hU ⟩ ;
  refine' isOpen_iff_forall_mem_open.mpr _;
  intro U hU
  obtain ⟨A, hA₁, hA₂⟩ := h_preimage U hU
  use {V : Remainder | A ∈ V.1};
  exact ⟨ fun V hV => hA₂ V hV, by exact ⟨ { u : Ultrafilter ℕ | A ∈ u }, by exact ultrafilter_isOpen_basic A, by aesop ⟩, hA₁ ⟩

/-
Governance at an ultrafilter can be made simultaneous through any finite upper
order on one member of the ultrafilter.
-/
theorem govUpToOn_of_govAtU {U : Remainder} {L : ℚ⸨X⸩} {a : ℕ → ℝ}
    (h : GovAtU U L a) (K : ℤ) :
    ∃ S : Set ℕ, S ∈ U.1 ∧ QPCF.GovernsUpToOn K S L a := by
  obtain ⟨ S, hS ⟩ := h ( L.order - 1 );
  refine' ⟨ _, Filter.inter_mem hS ( Filter.biInter_mem ( Finset.finite_toSet ( Finset.Icc ( HahnSeries.order L ) K ) ) |>.2 fun n hn => _ ), fun N hN => _ ⟩;
  use fun n => { m : ℕ | 1 ≤ m ∧ |a m - pval L n m| ≤ Classical.choose ( h n ) * ( m : ℝ ) ^ ( - ( n + 1 ) ) };
  · exact Classical.choose_spec ( h n );
  · by_cases hN' : N < HahnSeries.order L;
    · refine' ⟨ S, _ ⟩;
      filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn hn';
      simp_all +decide [ pval ];
      convert hn'.1.2.trans _ using 1;
      · congr! 2;
        congr! 1;
        ext k; by_cases hk : k ≤ N <;> by_cases hk' : k < HahnSeries.order L <;> simp +decide [ hk, hk' ] ;
        · linarith;
        · exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| by linarith;
      · gcongr;
        · contrapose! hn';
          exact fun h => absurd h.2 ( by nlinarith [ show ( n : ℝ ) ^ HahnSeries.order L > 0 by positivity, show ( |a n - ∑ᶠ ( k : ℤ ) ( _ : k < HahnSeries.order L ), ( L.coeff k : ℝ ) * ( n ^ k : ℝ ) ⁻¹| : ℝ ) ≥ 0 by positivity, inv_pos.mpr ( show ( n : ℝ ) ^ HahnSeries.order L > 0 by positivity ) ] );
        · rw [ ← zpow_neg ];
          exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith );
    · use Classical.choose ( h N );
      simp +zetaDelta at *;
      exact ⟨ 1, fun n hn₁ hn₂ hn₃ hn₄ => hn₄ N hN' hN |>.2 ⟩

/-- The finite-depth branch package on a set selected by the ultrafilter.  The
polynomials are exposed as the canonical branch-floor polynomials so the same witness
can be used for condition (C). -/
theorem beta_caseA_depth
    {L : ℚ⸨X⸩} {a : ℕ → ℝ} {U : Remainder}
    (hgov : GovAtU U L a) (hirr : ¬ QPCF.IsRat L) (J : ℕ) :
    let β := QPCF.threadBranch L (threadOf U)
    ∃ S : Set ℕ, S ∈ U.1 ∧
      (∀ j : Fin (J + 1), ∀ᶠ n : ℕ in atTop, n ∈ S →
        QPCF.realPQ j.1 (a n) =
          ((((QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) : ℚ) : ℝ)) ∧
      (∀ j : Fin (J + 1), ∀ n : ℕ, n ∈ S → 1 ≤ n →
        ∃ z : ℤ, (QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j : Fin (J + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop, n ∈ S →
        1 ≤ (QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) := by
  let t := threadOf U
  let β := QPCF.threadBranch L t
  let D := QPCF.allResModulus L J
  have hD : 0 < D := QPCF.allResModulus_pos _ _
  have hDfac : D ∣ D.factorial := Nat.dvd_factorial hD le_rfl
  have hsub0 : QPCF.ThreadClass t D ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} := by
    intro n hn
    have hh := QPCF.threadClass_modEq_proj_val t D D hDfac hn
    change n ≡ (QPCF.ZHat.proj D t).val % D [MOD D]
    exact hh.trans (Nat.mod_modEq (QPCF.ZHat.proj D t).val D).symm
  obtain ⟨Md, c, K₀, hc, hnd⟩ := β.branch_nondeg hirr J
  obtain ⟨K₇, htrack⟩ := β.branch_tracking hirr J
  set Kbound := max K₀ K₇
  set Nsched : ℕ → ℕ := fun m =>
    (∑ i ∈ Finset.Icc m J, 2 * Md i) + Kbound + 1
  have hbud : ∀ m ≤ J, 2 * Md m < Nsched m := by
    intro m hm
    have hle : 2 * Md m ≤ ∑ i ∈ Finset.Icc m J, 2 * Md i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2 * Md i))
        (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    simp only [Nsched]
    omega
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * Md m ≤ Nsched m := by
    intro m hm
    have hsplit : ∑ i ∈ Finset.Icc m J, 2 * Md i =
        (∑ i ∈ Finset.Icc (m + 1) J, 2 * Md i) + 2 * Md m := by
      have hunion : Finset.Icc m J = insert m (Finset.Icc (m + 1) J) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hunion, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    simp only [Nsched]
    omega
  obtain ⟨S₀, hS₀, hgu₀⟩ := govUpToOn_of_govAtU hgov ((Nsched 0 : ℤ) - 1)
  let S := S₀ ∩ QPCF.ThreadClass t D
  have hS : S ∈ U.1 := Filter.inter_mem hS₀ (threadClass_threadOf_mem U D)
  have hsub : S ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} :=
    fun n hn => hsub0 hn.2
  have hgu : QPCF.GovernsUpToOn ((Nsched 0 : ℤ) - 1) S L a :=
    hgu₀.subset Set.inter_subset_left
  have hstab : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ∈ S →
      QPCF.realPQ m (a n) =
        (⌊QPCF.realGaussIter m (QPCF.pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
    refine QPCF.formal_stability_i_governs_on_finite S a L ((Nsched 0 : ℤ) - 1)
      J Md Nsched c hc le_rfl hgu hbud hsched ?_
    intro m hm
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₀le : K₀ ≤ Nsched 0 - 1 := by simp only [Nsched, Kbound]; omega
    filter_upwards [hnd (Nsched 0 - 1) hK₀le m hm] with n hn hnS
    rw [← hcast]
    exact hn (hsub hnS)
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · intro j
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₇le : K₇ ≤ Nsched 0 - 1 := by simp only [Nsched, Kbound]; omega
    filter_upwards [hstab j j.is_le, htrack (Nsched 0 - 1) hK₇le j j.is_le]
      with n hn hn' hnS
    rw [hn hnS, ← QPCF.bfloorVal_eq_bfloorPoly_eval, ← hcast]
    exact hn' (hsub hnS)
  · intro j n hnS hn1
    have hclass : n ≡ β.b j [MOD β.Ds j] := β.class_subset j.is_le (hsub hnS)
    obtain ⟨z, hz⟩ := QPCF.bfloorVal_intVal (β.hper j) (β.b j) hn1 hclass
    exact ⟨z, by rw [← QPCF.bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · intro j hj
    filter_upwards [QPCF.eventually_one_le_bfloorPoly_on_branch hirr β J j j.is_le hj]
      with n hn hnS
    exact hn (hsub hnS)

/-
Irrational values of a β-governing family satisfy arm A at every depth and the
sum-form condition (C) at the given free ultrafilter.
-/
theorem beta_forward_irrational
    (F : C(Remainder, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovBeta F a)
    (U : Remainder) (hirr : ¬ QPCF.IsRat (F U)) :
    (∀ m : ℕ, ArmAU a U m) ∧ CondCU a U := by
  have := @beta_caseA_depth;
  refine' ⟨ fun m => _, fun B => _ ⟩;
  · obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := this ( hgov U ) hirr m;
    exact ⟨ S, hS₁, _, hS₂, hS₃, hS₄ ⟩;
  · obtain ⟨ m, hdeg ⟩ := QPCF.branch_degree_growth hirr ( QPCF.threadBranch ( F U ) ( threadOf U ) ) B;
    obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := this ( hgov U ) hirr m;
    exact ⟨ m, S, hS₁, _, hS₂, hS₃, hS₄, by simpa only [ Finset.sum_range ] using hdeg ⟩

end QPCF.Beta