import Gamma.ArmA

/-! # γ₂: parametrized forward direction -/

namespace QPCF.Gamma

open Filter Topology
open scoped BigOperators LaurentSeries
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (B : GoverningStructure)


/-- A factorial residue class, as an element of the governing Boolean algebra. -/
def gammaResidueClass (M : ℕ) (r : ZMod M.factorial) : BSet B :=
  ⟨{n : ℕ | (n : ZMod M.factorial) = r}, B.eventuallyPeriodic_mem <| by
    refine ⟨fun n => decide ((n : ZMod M.factorial) = r), ?_, 0, M.factorial,
      Nat.factorial_pos M, ?_⟩
    · ext n; simp
    · intro n hn
      simp only [decide_eq_decide]
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]⟩

/-- The residue class modulo `M!` selected by `U`. -/
noncomputable def gammaSelectedResidue (U : gammaRemainder B) (M : ℕ) : ZMod M.factorial :=
  Classical.choose (existsUnique_mem_finitePartition B U Finset.univ
    (gammaResidueClass B M)
    (by
      intro i hi j hj hij
      simp only [Set.disjoint_left]
      intro n hni hnj
      exact hij (hni.symm.trans hnj))
    (by
      have heq : (⋃ r : ZMod M.factorial, (gammaResidueClass B M r : Set ℕ)) = Set.univ := by
        ext n; simp [gammaResidueClass]
      simpa [heq]))

lemma gammaSelectedResidue_mem (U : gammaRemainder B) (M : ℕ) :
    U.1.Mem (gammaResidueClass B M (gammaSelectedResidue B U M)) := by
  exact (Classical.choose_spec (existsUnique_mem_finitePartition B U Finset.univ
    (gammaResidueClass B M)
    (by
      exact fun x _ y _ hxy => Set.disjoint_left.mpr fun n hn hn' => hxy <| hn.symm.trans hn')
    (by
      have heq : (⋃ r : ZMod M.factorial, (gammaResidueClass B M r : Set ℕ)) = Set.univ := by
        ext n; simp [gammaResidueClass]
      simpa [heq]))).1.2

lemma gammaSelectedResidue_unique (U : gammaRemainder B) (M : ℕ) (r : ZMod M.factorial)
    (hr : U.1.Mem (gammaResidueClass B M r)) :
    r = gammaSelectedResidue B U M := by
  obtain ⟨s, hs⟩ := existsUnique_mem_finitePartition B U Finset.univ
    (gammaResidueClass B M)
    (by exact fun x _ y _ hxy => Set.disjoint_left.mpr fun n hn hn' => hxy <| hn.symm.trans hn')
    (by
      have heq : (⋃ r : ZMod M.factorial, (gammaResidueClass B M r : Set ℕ)) = Set.univ := by
        ext n; simp [gammaResidueClass]
      simpa [heq])
  exact (hs.2 r ⟨Finset.mem_univ _, hr⟩).trans
    (hs.2 (gammaSelectedResidue B U M) ⟨Finset.mem_univ _, gammaSelectedResidue_mem B U M⟩).symm

/-- The profinite integer selected levelwise by a free ultrafilter. -/
noncomputable def gammaThreadOf (U : gammaRemainder B) : ZHat := by
  refine ⟨fun M => gammaSelectedResidue B U M, ?_⟩
  intro M
  apply gammaSelectedResidue_unique B U M
  apply U.1.superset_mem (S := gammaResidueClass B (M + 1) _)
    (T := gammaResidueClass B M _) _ (gammaSelectedResidue_mem B U (M + 1))
  intro n hn
  simpa [gammaResidueClass, QPCF.transZMF] using congr_arg (QPCF.transZMF M) hn

/-- Every factorial residue class of the selected thread belongs to its ultrafilter. -/
theorem threadClass_gammaThreadOf_mem (U : gammaRemainder B) (M : ℕ) :
    U.1.Mem ⟨QPCF.ThreadClass (gammaThreadOf B U) M,
      (gammaResidueClass B M (gammaSelectedResidue B U M)).2⟩ := by
  exact gammaSelectedResidue_mem B U M

/-- The selected-thread map is continuous. -/
theorem continuous_gammaThreadOf : Continuous (gammaThreadOf B) := by
  refine Continuous.subtype_mk (continuous_pi fun M => ?_) _
  rw [continuous_iff_continuousAt]
  intro U
  rw [continuousAt_def]
  intro s hs
  apply mem_of_superset
    ((basicClopen_isClopen B (gammaResidueClass B M (gammaSelectedResidue B U M))).isOpen.mem_nhds
      (gammaSelectedResidue_mem B U M))
  intro V hV
  have heq := gammaSelectedResidue_unique B V M _ hV
  change gammaSelectedResidue B V M ∈ s
  rw [← heq]
  exact mem_of_mem_nhds hs


/-- Governance at a γ-ultrafilter can be made simultaneous through any finite upper
order on one bundled member. -/
theorem gammaGovUpToOn_of_govAt {U : gammaRemainder B} {L : ℚ⸨X⸩} {a : ℕ → ℝ}
    (h : GovAtGamma B U L a) (K : ℤ) :
    ∃ S : BSet B, U.1.Mem S ∧ QPCF.GovernsUpToOn K S.1 L a := by
  let f : Fin (Int.toNat (K - L.order) + 1) → BSet B := fun j =>
    Classical.choose (Classical.choose_spec (h (L.order + j.1)))
  let T₀ := bsetIInter B (Int.toNat (K - L.order)) f
  let Sbase : BSet B := Classical.choose (Classical.choose_spec (h (L.order - 1)))
  let T : BSet B := ⟨Sbase.1 ∩ T₀.1, B.inter_mem Sbase.2 T₀.2⟩
  refine ⟨T, U.1.inter_mem
    (Classical.choose_spec (Classical.choose_spec (h (L.order - 1)))).1
    (mem_bsetIInter B U _ f fun j =>
      (Classical.choose_spec (Classical.choose_spec (h (L.order + j.1)))).1), ?_⟩
  intro N hN
  by_cases hlow : N < L.order
  · let C := Classical.choose (h (L.order - 1))
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    intro hnT
    have hbase := (Classical.choose_spec
      (Classical.choose_spec (h (L.order - 1)))).2 n hnT.1 hn
    have hpN : QPCF.pval L N n = 0 := by
      rw [QPCF.pval_eq_finset_sum]
      exact Finset.sum_eq_zero fun k hk => by
        rw [HahnSeries.coeff_eq_zero_of_lt_order (by
          have := (Finset.mem_Icc.mp hk).2
          omega)]
        simp
    have hpbase : QPCF.pval L (L.order - 1) n = 0 := by
      rw [QPCF.pval_eq_finset_sum]
      exact Finset.sum_eq_zero fun k hk => by
        rw [HahnSeries.coeff_eq_zero_of_lt_order (by
          have := (Finset.mem_Icc.mp hk).2
          omega)]
        simp
    rw [hpbase] at hbase
    rw [hpN]
    have hC : 0 ≤ C := by
      have hp : 0 < (n : ℝ) ^ (-(L.order - 1 + 1)) := by positivity
      have hm : 0 ≤ C * (n : ℝ) ^ (-(L.order - 1 + 1)) :=
        le_trans (abs_nonneg _) hbase
      exact nonneg_of_mul_nonneg_left hm hp
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (mod_cast hn) (by omega)) hC)
  · have hidx : Int.toNat (N - L.order) < Int.toNat (K - L.order) + 1 := by omega
    let j : Fin (Int.toNat (K - L.order) + 1) :=
      ⟨Int.toNat (N - L.order), hidx⟩
    have hj : L.order + (j.1 : ℤ) = N := by
      simp only [j]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (not_lt.mp hlow))]
      omega
    let C := Classical.choose (h (L.order + j.1))
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    intro hnT
    have hsub := bsetIInter_subset B _ f j hnT.2
    change n ∈ (Classical.choose (Classical.choose_spec
      (h (L.order + j.1))) : BSet B).1 at hsub
    have hs := (Classical.choose_spec
      (Classical.choose_spec (h (L.order + j.1)))).2 n hsub hn
    rw [← hj]
    exact hs

theorem gamma_caseA_depth
    {L : ℚ⸨X⸩} {a : ℕ → ℝ} {U : gammaRemainder B}
    (hgov : GovAtGamma B U L a) (hirr : ¬ QPCF.IsRat L) (J : ℕ) :
    let β := QPCF.threadBranch L (gammaThreadOf B U)
    ∃ S : BSet B, U.1.Mem S ∧
      (∀ j : Fin (J + 1), ∀ᶠ n : ℕ in atTop, n ∈ S.1 →
        QPCF.realPQ j.1 (a n) =
          ((((QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) : ℚ) : ℝ)) ∧
      (∀ j : Fin (J + 1), ∀ n : ℕ, n ∈ S.1 → 1 ≤ n →
        ∃ z : ℤ, (QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j : Fin (J + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop, n ∈ S.1 →
        1 ≤ (QPCF.bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) := by
  let t := gammaThreadOf B U
  let β := QPCF.threadBranch L t
  let D := QPCF.allResModulus L J
  have hD : 0 < D := QPCF.allResModulus_pos _ _
  have hDfac : D ∣ D.factorial := Nat.dvd_factorial hD le_rfl
  let R := gammaResidueClass B D (gammaSelectedResidue B U D)
  have hsub0 : R.1 ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} := by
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
  obtain ⟨S₀, hS₀, hgu₀⟩ := gammaGovUpToOn_of_govAt B hgov ((Nsched 0 : ℤ) - 1)
  let S : BSet B := ⟨S₀.1 ∩ R.1, B.inter_mem S₀.2 R.2⟩
  have hS : U.1.Mem S := U.1.inter_mem hS₀ (gammaSelectedResidue_mem B U D)
  have hsub : S.1 ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} :=
    fun n hn => hsub0 hn.2
  have hgu : QPCF.GovernsUpToOn ((Nsched 0 : ℤ) - 1) S.1 L a :=
    hgu₀.subset Set.inter_subset_left
  have hstab : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ∈ S.1 →
      QPCF.realPQ m (a n) =
        (⌊QPCF.realGaussIter m (QPCF.pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
    refine QPCF.formal_stability_i_governs_on_finite S.1 a L ((Nsched 0 : ℤ) - 1)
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
theorem gamma_forward_irrational
    (F : C(gammaRemainder B, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovGamma B F a)
    (U : gammaRemainder B) (hirr : ¬ QPCF.IsRat (F U)) :
    (∀ m : ℕ, ArmAGamma B a U m) ∧ CondCGamma B a U := by
  have := @gamma_caseA_depth;
  refine' ⟨ fun m => _, fun D₀ => _ ⟩;
  · obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := this B ( hgov U ) hirr m;
    exact ⟨ S, hS₁, _, hS₂, hS₃, hS₄ ⟩;
  · obtain ⟨ m, hdeg ⟩ := QPCF.branch_degree_growth hirr
      (QPCF.threadBranch (F U) (gammaThreadOf B U)) D₀
    obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := this B (hgov U) hirr m;
    exact ⟨ m, S, hS₁, _, hS₂, hS₃, hS₄, by simpa only [ Finset.sum_range ] using hdeg ⟩


theorem gamma_armB_of_termination
    {L : ℚ⸨X⸩} {a : ℕ → ℝ} {U : gammaRemainder B}
    (hgov : GovAtGamma B U L a) (d : ℕ) (hnd : QPCF.CFNondegThrough L d)
    (hterm : QPCF.fFract L d = 0) :
    ArmBGamma B a U := by
  obtain ⟨ P, Q, hQ, h ⟩ := QPCF.terminating_eq_polyExpansion_div L d hnd hterm;
  -- By definition of `GovAtU`, for any `k`, there exists a constant `C` such that the error term is bounded by `C * n^(-(k+1))`.
  have h_error_bound : ∀ k : ℕ, ∃ C : ℝ, ∃ S : BSet B, U.1.Mem S ∧
      ∀ n ∈ S.1, 1 ≤ n →
        |a n - (P.eval (n : ℚ) / Q.eval (n : ℚ) : ℝ)| ≤
          C * (n : ℝ) ^ (-(k + 1) : ℤ) := by
    intro k
    obtain ⟨C, S, hS, hC⟩ := hgov k;
    obtain ⟨ D, hD ⟩ := QPCF.ratSeq_governs_expansion P Q hQ k;
    rw [Filter.eventually_atTop] at hD
    obtain ⟨M, hM⟩ := hD
    let T : BSet B := ⟨S.1 ∩ (bsetTail B M).1, B.inter_mem S.2 (bsetTail B M).2⟩
    refine ⟨C + D, T, U.1.inter_mem hS (mem_bsetTail B U M), ?_⟩
    intro n hnT hn1
    have ha := hC n hnT.1 hn1
    have hb := hM n hnT.2
    rw [h] at ha
    rw [abs_sub_le_iff] at ha ⊢
    rw [abs_sub_le_iff] at hb
    constructor <;> linarith
  refine' ⟨ P, Q, hQ, fun k => _ ⟩;
  obtain ⟨ C, S, hS, hC ⟩ := h_error_bound k;
  let T : BSet B := ⟨S.1 ∩ (bsetTail B (⌈C⌉₊ + 1)).1, B.inter_mem S.2 (bsetTail B (⌈C⌉₊ + 1)).2⟩
  refine' ⟨ T, U.1.inter_mem hS (mem_bsetTail B U _), _ ⟩;
  have hQ_nonzero : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) ≠ 0 := by
    exact ( Q.roots.toFinset.finite_toSet.bddAbove.elim fun N hN => Filter.eventually_atTop.mpr ⟨ ⌊N⌋₊ + 1, fun n hn => by exact fun h => not_lt_of_ge ( hN <| by aesop ) <| Nat.lt_of_floor_lt hn ⟩ );
  filter_upwards [ hQ_nonzero ] with n hn
  intro hnT
  have hn' : ⌈C⌉₊ < n := by exact hnT.2
  have hn₂ := hC n hnT.1 (by omega)
  norm_cast at * ; simp_all +decide [ zpow_add₀, zpow_neg ];
  refine le_trans hn₂ ?_; rw [ mul_inv_le_iff₀ (pow_pos (by exact_mod_cast (show 0 < n from by omega)) _) ] ; ring_nf; norm_cast;
  have hn₁ : 1 ≤ n := by omega
  simpa [ mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( zero_lt_one.trans_le hn₁ ) ] using Nat.le_ceil C |> le_trans <| mod_cast by nlinarith [ pow_pos ( zero_lt_one.trans_le hn₁ ) k ] ;

/-
Rational values of a β-governing family satisfy the terminating arm.
-/
theorem gamma_forward_rational
    (F : C(gammaRemainder B, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovGamma B F a)
    (U : gammaRemainder B) (hrat : QPCF.IsRat (F U)) :
    ArmBGamma B a U := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, QPCF.fFract (F U) d = 0 :=
    (QPCF.terminates_iff_isRat_uncond).2 hrat
  contrapose! hd
  induction' d using Nat.strong_induction_on with d ih
  exact fun h => hd (gamma_armB_of_termination B (hgov U) d
    (fun m hm => ih m hm) h)

/-- The γ₂ forward transport, retaining every witness in `B`. -/
theorem gamma2_engine_forward :
    ∀ (F : C(gammaRemainder B, ℚ⸨X⸩)) (a : ℕ → ℝ), GovGamma B F a →
      ∀ U : gammaRemainder B, ResolvedGamma B a U := by
  intro F a hgov U
  by_cases hrat : QPCF.IsRat (F U)
  · exact Or.inl (gamma_forward_rational B F a hgov U hrat)
  · exact Or.inr (gamma_forward_irrational B F a hgov U hrat)

/-- The γ₂ arm-A germ and its governance. -/
theorem gamma2_engine_armA_germ :
    ∀ (a : ℕ → ℝ) (U : gammaRemainder B),
      (∀ m, ArmAGamma B a U m) → CondCGamma B a U →
      ∃ g : ℚ⸨X⸩, GovAtGamma B U g a := by
  intro a U hA hCond
  exact ⟨gammaArmAGerm B a U hA hCond,
    gamma_armA_germ_governs B a U hA hCond⟩

/-- The γ₂ arm-B rational germ governs on its selected witnesses. -/
theorem gamma2_engine_armB_germ :
    ∀ (a : ℕ → ℝ) (U : gammaRemainder B) (P Q : Polynomial ℚ), Q ≠ 0 →
      (∀ k : ℕ, ∃ S : BSet B, U.1.Mem S ∧
        ∀ᶠ n in atTop, n ∈ S.1 → Q.eval (n : ℚ) ≠ 0 ∧
          |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
            ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-(k : ℤ))) →
      GovAtGamma B U (QPCF.polyExpansion P * (QPCF.polyExpansion Q)⁻¹) a := by
  intro a U P Q hQ hflat N
  obtain ⟨S, hS_mem, hS_flat⟩ := hflat (Int.toNat (N + 1))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S.1 →
      |a n - QPCF.pval
        (QPCF.polyExpansion P * (QPCF.polyExpansion Q)⁻¹) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S.1 →
        |QPCF.pval (QPCF.polyExpansion P * (QPCF.polyExpansion Q)⁻¹) N n -
          (P.eval (n : ℚ) / Q.eval (n : ℚ) : ℝ)| ≤
          C * (n : ℝ) ^ (-(N + 1)) := by
      obtain ⟨C, hC⟩ := QPCF.ratSeq_governs_expansion P Q hQ N
      exact ⟨C, by
        filter_upwards [hC] with n hn hnS
        rw [abs_sub_comm]
        exact hn⟩
    use C + 1
    filter_upwards [hS_flat, hC, Filter.eventually_gt_atTop 0] with n hn hn' hn''
    intro hnS
    have h_bound :
        |a n - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)| ≤
          (n : ℝ) ^ (-(N + 1)) := by
      exact le_trans (hn hnS).2 (le_trans (by norm_num)
        (zpow_le_zpow_right₀ (mod_cast hn'') (neg_le_neg (Int.self_le_toNat _))))
    exact abs_le.mpr ⟨by
      linarith [abs_le.mp h_bound, abs_le.mp (hn' hnS)], by
      linarith [abs_le.mp h_bound, abs_le.mp (hn' hnS)]⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
  let T : BSet B := ⟨S.1 ∩ {n | n ≥ M} ∩ {n | 1 ≤ n},
    B.inter_mem (B.inter_mem S.2
      (cofinite_mem B (Set.finite_iff_bddAbove.mpr
        ⟨M, fun n hn => not_lt.mp fun h => hn h.le⟩)))
      (cofinite_mem B (Set.finite_iff_bddAbove.mpr
        ⟨1, fun n hn => not_lt.mp fun h => hn h.le⟩))⟩
  refine ⟨C, T, ?_, ?_⟩
  · exact U.1.inter_mem (U.1.inter_mem hS_mem
      (U.2 ⟨{n | n ≥ M}, cofinite_mem B (Set.finite_iff_bddAbove.mpr
        ⟨M, fun n hn => not_lt.mp fun h => hn h.le⟩)⟩
        (Set.finite_iff_bddAbove.mpr ⟨M, fun n hn => not_lt.mp fun h => hn h.le⟩)))
      (U.2 ⟨{n | 1 ≤ n}, cofinite_mem B (Set.finite_iff_bddAbove.mpr
        ⟨1, fun n hn => not_lt.mp fun h => hn h.le⟩)⟩
        (Set.finite_iff_bddAbove.mpr ⟨1, fun n hn => not_lt.mp fun h => hn h.le⟩))
  · intro n hnT hn1
    exact hM n hnT.1.2 hnT.1.1

/- The former conjunction `gamma2_engine` is retired: its three components are
available as the named theorems `gamma2_engine_forward`,
`gamma2_engine_armA_germ`, and `gamma2_engine_armB_germ`. -/

/-- The full γ₂ forward statement, with every witness set retained in `B`. -/
theorem gamma_forward
    (F : C(gammaRemainder B, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovGamma B F a) :
    ∀ U : gammaRemainder B, ResolvedGamma B a U :=
  gamma2_engine_forward B F a hgov

end QPCF.Gamma
