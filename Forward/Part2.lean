import Forward.Rigidity
import Forward.CaseB

/-!
# Analytic layer, part 2: corrected thread-relative forward inclusion

The retired finite-depth arm with a positive-degree requirement is retained under the
name `RetiredArmA` solely so that `Forward.Part2Obstruction` continues to document its
counterexample.  The corrected arm has no degree requirement; condition (C) is instead
an unbounded sum of degrees.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators LaurentSeries

/-- The natural numbers lying in the level-`M` cylinder through `t`. -/
def ThreadClass (t : ZHat) (M : ℕ) : Set ℕ :=
  {n | ZHat.proj M (ZHat.ofNat n) = ZHat.proj M t}

/-- The disproved old arm, retained only for the certified obstruction file. -/
def RetiredArmA (a : ℕ → ℝ) (t : ZHat) (m : ℕ) : Prop :=
  ∃ (M : ℕ) (p : Fin (m + 1) → Polynomial ℚ),
    (∀ j : Fin (m + 1), ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ j : Fin (m + 1), ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t M →
      ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
      n ∈ ThreadClass t M → 1 ≤ (p j).eval (n : ℚ)) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 → 1 ≤ (p j).natDegree)

/-- Corrected arm A: tracking, integer values, and eventual positivity at positive
continued-fraction depths.  There is deliberately no degree clause. -/
def ArmA' (a : ℕ → ℝ) (t : ZHat) (m : ℕ) : Prop :=
  ∃ (M : ℕ) (p : Fin (m + 1) → Polynomial ℚ),
    (∀ j : Fin (m + 1), ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ j : Fin (m + 1), ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t M →
      ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
      n ∈ ThreadClass t M → 1 ≤ (p j).eval (n : ℚ))

/-- Sum-form condition (C), existentially packaged with its tracking witness. -/
def CondC (a : ℕ → ℝ) (t : ZHat) : Prop :=
  ∀ B : ℕ, ∃ (m M : ℕ) (p : Fin (m + 1) → Polynomial ℚ),
    (∀ j : Fin (m + 1), ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ j : Fin (m + 1), ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t M →
      ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
      n ∈ ThreadClass t M → 1 ≤ (p j).eval (n : ℚ)) ∧
    B ≤ ∑ j : Fin (m + 1), (p j).natDegree

/-- Arm B is tracking-free: on a level which may depend on the requested order, `a`
is flat-close to one fixed rational function. -/
def ArmB (a : ℕ → ℝ) (t : ZHat) : Prop :=
  ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
    ∀ k : ℕ, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      Q.eval (n : ℚ) ≠ 0 ∧
      |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))|
        ≤ (n : ℝ) ^ (-(k : ℤ))

/-- Corrected thread-relative Definition 3.2. -/
def CorrectedDef32TR' (a : ℕ → ℝ) : Prop :=
  ∀ t : ZHat, ArmB a t ∨ ((∀ m : ℕ, ArmA' a t m) ∧ CondC a t)

/-- The corrected thread-relative continued-fraction space. -/
def SCF_TR' : Set (ℕ → ℝ) := {a | CorrectedDef32TR' a}

/-- R1: the constant-one sequence belongs via arm B, with `P = Q = 1`. -/
theorem one_mem_SCF_TR' : (fun _ : ℕ => (1 : ℝ)) ∈ SCF_TR' := by
  intro t
  left
  refine ⟨1, 1, by simp, fun k => ⟨0, ?_⟩⟩
  filter_upwards with n
  intro hn
  exact ⟨by simp, by simp⟩

/-- R2: the retired universal constant-disproof is inapplicable. -/
theorem regression_retired_constant_disproof_not_applicable' :
    ¬ (∀ c : ℝ, ¬ CorrectedDef32TR' (fun _ : ℕ => c)) := by
  intro h
  exact h 1 one_mem_SCF_TR'

/-- A formal floor is exactly the expansion at infinity of its polynomial value. -/
theorem fFloor_eq_polyExpansion_pvalPoly (L : ℚ⸨X⸩) (j : ℕ) :
    fFloor L j = polyExpansion (pvalPoly (fFloor L j)) := by
  have h_fFloor_eq_poly : ∀ k : ℤ, (fFloor L j).coeff k = (polyExpansion (pvalPoly (fFloor L j))).coeff k := by
    intro k
    by_cases hk_pos : 0 < k
    · have hz : ∀ k : ℤ, 0 < k → (fFloor L j).coeff k = 0 := by
        intro k hk
        convert HahnSeries.coeff_truncLT _ _ _
        grind
      rw [hz k hk_pos, polyExpansion_coeff_pos]
      aesop
    · cases' Int.eq_nat_or_neg k with hk hk <;> simp_all +decide [polyExpansion_coeff]
      cases hk <;> simp_all +decide [fFloor]
      · unfold pvalPoly polyExpansion
        simp +decide [Finset.sum_range_succ']
        rw [Finset.sum_eq_zero] <;> norm_num
        · rw [Finset.sum_eq_single 0] <;> norm_num
          · intros; omega
          · exact fun h => by rw [HahnSeries.coeff_eq_zero_of_lt_order]; aesop
        · grind +suggestions
      · rw [polyExpansion_coeff]
        unfold pvalPoly
        rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single (-hk : ℤ)] <;> norm_num
        · omega
        · grind +suggestions
  ext k
  exact h_fFloor_eq_poly k

/-- Fundamental terminating-value identity in polynomial form, including depth zero. -/
theorem terminating_eq_polyExpansion_div (L : ℚ⸨X⸩) (d : ℕ)
    (hnd : CFNondegThrough L d) (hterm : fFract L d = 0) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      L = polyExpansion P * (polyExpansion Q)⁻¹ := by
  by_cases hd : d = 0
  · use pvalPoly (fFloor L 0), 1
    simp_all +decide [CFNondegThrough]
    convert fFloor_eq_polyExpansion_pvalPoly L 0 using 1
    · convert gaussIter_split L 0 using 1 <;> aesop
    · unfold polyExpansion; norm_num
  · induction' d with d ih generalizing L
    · contradiction
    · obtain ⟨P, Q, hQ, hL⟩ : ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ gaussIter 1 L = polyExpansion P * (polyExpansion Q)⁻¹ := by
        by_cases hd : d = 0
        · use pvalPoly (fFloor (gaussIter 1 L) 0), 1
          simp_all +decide [CFNondegThrough]
          convert fFloor_eq_polyExpansion_pvalPoly (gaussIter 1 L) 0 using 1
          · convert gaussIter_split (gaussIter 1 L) 0 using 1
            simp_all +decide [fFloor, fFract]
          · unfold polyExpansion; norm_num
        · apply ih (gaussIter 1 L)
          · intro j hj; convert hnd (j + 1) (by linarith) using 1
          · convert hterm using 1
          · assumption
      obtain ⟨R, hR⟩ : ∃ R : Polynomial ℚ, fFloor L 0 = polyExpansion R :=
        ⟨_, fFloor_eq_polyExpansion_pvalPoly L 0⟩
      have hL_def : L = fFloor L 0 + (gaussIter 1 L)⁻¹ := by
        convert gaussIter_split L 0 using 1
        rw [fFract_inv_eq]
        norm_num
      rw [hL_def, hR, hL]
      by_cases hP : P = 0 <;> simp +decide [hP, hQ, mul_assoc, mul_comm, mul_left_comm]
      · norm_num [hP, polyExpansion] at *
        exact ⟨R, 1, by norm_num, by norm_num⟩
      · refine ⟨R * P + Q, P, hP, ?_⟩
        rw [show polyExpansion (R * P + Q) = polyExpansion R * polyExpansion P + polyExpansion Q from ?_]
        · simp +decide [add_mul, mul_assoc, mul_comm, mul_left_comm, hP, hQ, polyExpansion_ne_zero]
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (polyExpansion_ne_zero _ hP), one_mul]
        · apply polyExpansion_governs (R * P + Q) |> fun h => h.unique (by
            convert Governs.add (Governs.mul (polyExpansion_governs R) (polyExpansion_governs P)) (polyExpansion_governs Q) using 1
            norm_num [Polynomial.eval_add, Polynomial.eval_mul])

/-
A positive-depth real partial quotient is at least one whenever the preceding
complete quotient has nonzero fractional part.
-/
theorem one_le_realPQ_succ_of_fract_ne_zero (x : ℝ) (j : ℕ)
    (h : Int.fract (realGaussIter j x) ≠ 0) :
    1 ≤ realPQ (j + 1) x := by
  grind +suggestions

/-
Branch floor values at positive depths are eventually at least one on their
branch class.
-/
theorem eventually_one_le_bfloorPoly_on_branch {L : ℚ⸨X⸩} (hL : ¬ IsRat L)
    (β : BranchDatum L) (J : ℕ) :
    ∀ m ≤ J, 1 ≤ m → ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
      1 ≤ (bfloorPoly (β.tower m) (β.Ds m) (β.b m)).eval (n : ℚ) := by
  intro m hm₁ hm₂
  simp_all +decide [ BranchDatum.branch_nondeg, BranchDatum.branch_tracking ];
  -- Apply branch_nondeg and branch_tracking, not tower-order cases. Obtain `(M,c,K0,hc,hnd) := β.branch_nondeg hL J` and `(K7,htrack) := β.branch_tracking hL J`; choose K=max K0 K7. For m>=1, let j=m-1. `hnd K ... j (j≤J)` eventually gives `c/n^(M j) ≤ Int.fract (realGaussIter j (pval L K n))`, hence that fract is nonzero (also eventually n>0). Apply `one_le_realPQ_succ_of_fract_ne_zero` to get `1 ≤ realPQ m (pval L K n)`. But `realPQ` is floor of realGaussIter m, and `htrack K ... m` identifies this floor with bfloorVal at m. Rewrite bfloorVal via `bfloorVal_eq_bfloorPoly_eval`.
  obtain ⟨M, c, K0, hc, hnd⟩ := β.branch_nondeg hL J
  obtain ⟨K7, htrack⟩ := β.branch_tracking hL J
  set K := max K0 K7 with hK;
  have h_fract_ne_zero : ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] → Int.fract (realGaussIter (m - 1) (pval L K n)) ≠ 0 := by
    filter_upwards [ hnd K ( le_max_left _ _ ) ( m - 1 ) ( Nat.sub_le_of_le_add <| by linarith ), Filter.eventually_gt_atTop 0 ] with n hn hn' using fun hn'' => ne_of_gt <| lt_of_lt_of_le ( by positivity ) ( hn hn'' |>.1 );
  obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp ( h_fract_ne_zero.and ( htrack K ( le_max_right K0 K7 ) m hm₁ ) );
  use N + 1;
  intro n hn hn'; specialize hN n ( by linarith ) ; simp_all +decide [ bfloorVal_eq_bfloorPoly_eval ] ;
  have := one_le_realPQ_succ_of_fract_ne_zero ( pval L ( max K0 K7 ) n ) ( m - 1 ) hN.1; rcases m with ( _ | m ) <;> simp_all +decide [ realPQ ] ;
  exact_mod_cast this

/-
A factorial cylinder at level `M` refines congruence modulo every divisor of `M!`.
-/
theorem threadClass_modEq_proj_val (t : ZHat) (M D : ℕ) (hDM : D ∣ M.factorial) :
    ThreadClass t M ⊆ {n : ℕ | n ≡ (ZHat.proj M t).val [MOD D]} := by
  intro n hn;
  have h_cong : n % M.factorial = (ZMod.val (ZHat.proj M t)) % M.factorial := by
    erw [ ← ZMod.natCast_eq_natCast_iff' ] ; aesop;
  exact Nat.ModEq.of_dvd hDM h_cong

/-
A higher factorial cylinder refines every lower one.
-/
theorem ThreadClass.antitone (t : ZHat) {M M' : ℕ} (hMM' : M ≤ M') :
    ThreadClass t M' ⊆ ThreadClass t M := by
  unfold ThreadClass; intros n hn; exact (by
  convert congr_arg ( ZMod.castHom ( show (_ : ℕ) ∣ _ from Nat.factorial_dvd_factorial hMM' ) _ ) hn using 1;
  grind +suggestions;
  exacts [ ZMod M.factorial, inferInstance, inferInstance ]);

/-- For every modulus, a sufficiently high factorial is divisible by it. -/
theorem exists_factorial_multiple (D : ℕ) (hD : 0 < D) : ∃ M : ℕ, D ∣ M.factorial := by
  exact ⟨D, Nat.dvd_factorial hD le_rfl⟩

/-- Abstract finite-order branch composition on a fixed class. -/
theorem caseA_on_class_of_governsUpTo
    {L : ℚ⸨X⸩} (hL : ¬ IsRat L) (a : ℕ → ℝ) (S : Set ℕ)
    (β : BranchDatum L) (J : ℕ)
    (hgu : ∀ K : ℤ, GovernsUpToOn K S L a)
    (hsub : S ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]}) :
    ∃ p : Fin (J + 1) → Polynomial ℚ,
      (∀ j : Fin (J + 1), ∀ᶠ n : ℕ in atTop, n ∈ S →
        realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j : Fin (J + 1), ∀ n : ℕ, 1 ≤ n → n ∈ S →
        ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j : Fin (J + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
        n ∈ S → 1 ≤ (p j).eval (n : ℚ)) := by
  obtain ⟨M, c, K₀, hc, hnd⟩ := β.branch_nondeg hL J
  obtain ⟨K₇, htrack⟩ := β.branch_tracking hL J
  set Kbound := max K₀ K₇
  set Nsched : ℕ → ℕ := fun m => (∑ i ∈ Finset.Icc m J, 2 * M i) + Kbound + 1
  have hNs0_ge : Kbound + 1 ≤ Nsched 0 := by simp only [Nsched]; omega
  have hbud : ∀ m ≤ J, 2 * M m < Nsched m := by
    intro m hm
    have hle : 2 * M m ≤ ∑ i ∈ Finset.Icc m J, 2 * M i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2 * M i))
        (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    simp only [Nsched]; omega
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m := by
    intro m hm
    have hsplit : ∑ i ∈ Finset.Icc m J, 2 * M i
        = (∑ i ∈ Finset.Icc (m + 1) J, 2 * M i) + 2 * M m := by
      have hunion : Finset.Icc m J = insert m (Finset.Icc (m + 1) J) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    simp only [Nsched]; omega
  have hstab : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ∈ S →
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
    refine formal_stability_i_governs_on_finite S a L ((Nsched 0 : ℤ) - 1)
      J M Nsched c hc le_rfl (hgu _) hbud hsched ?_
    intro m hm
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₀le : K₀ ≤ Nsched 0 - 1 := by omega
    filter_upwards [hnd (Nsched 0 - 1) hK₀le m hm] with n hn hnS
    rw [← hcast]
    exact hn (hsub hnS)
  refine ⟨fun j => bfloorPoly (β.tower j) (β.Ds j) (β.b j), ?_, ?_, ?_⟩
  · intro j
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₇le : K₇ ≤ Nsched 0 - 1 := by omega
    filter_upwards [hstab j j.is_le,
      htrack (Nsched 0 - 1) hK₇le j j.is_le] with n hn hn' hnS
    rw [hn hnS, ← bfloorVal_eq_bfloorPoly_eval, ← hcast]
    exact hn' (hsub hnS)
  · intro j n hn1 hnS
    have hclass : n ≡ β.b j [MOD β.Ds j] := β.class_subset j.is_le (hsub hnS)
    obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper j) (β.b j) hn1 hclass
    exact ⟨z, by rw [← bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · intro j hj
    filter_upwards [eventually_one_le_bfloorPoly_on_branch hL β J j j.is_le hj]
      with n hn hnS
    exact hn (hsub hnS)

/-- The residue of a profinite thread at the global branch modulus of depth `k`. -/
noncomputable def threadBranchResidue (L : ℚ⸨X⸩) (t : ZHat) (k : ℕ) : ℕ :=
  (ZHat.proj (allResModulus L k) t).val % allResModulus L k

/-- The residues cut out by a profinite thread are coherent along the global schedule. -/
theorem threadBranchResidue_coh (L : ℚ⸨X⸩) (t : ZHat) (k : ℕ) :
    threadBranchResidue L t (k + 1) ≡ threadBranchResidue L t k
      [MOD allResModulus L k] := by
  let D := allResModulus L k
  let E := allResModulus L (k + 1)
  have hD : 0 < D := allResModulus_pos L k
  have hDE : D ∣ E := allResModulus_dvd_succ L k
  have hE : 0 < E := allResModulus_pos L (k + 1)
  have hle : D ≤ E := Nat.le_of_dvd hE hDE
  have hp := ZHat.proj_mono t hle
  have hfac : (ZHat.proj E t).val % D.factorial =
      (ZHat.proj D t).val % D.factorial := by
    erw [← ZMod.natCast_eq_natCast_iff']
    simpa using hp
  have hmod : (ZHat.proj E t).val ≡ (ZHat.proj D t).val [MOD D] :=
    Nat.ModEq.of_dvd (Nat.dvd_factorial hD le_rfl) hfac
  change ((ZHat.proj E t).val % E) % D = ((ZHat.proj D t).val % D) % D
  rw [Nat.mod_mod_of_dvd _ hDE, Nat.mod_mod]
  exact hmod

/-
The tower attached to the thread residues is the corresponding global-frontier tower.
-/
theorem btower_threadBranchResidue_eq (L : ℚ⸨X⸩) (t : ZHat) (k : ℕ) :
    btower L (allResModulus L) (threadBranchResidue L t) k =
      allResTower L k (threadBranchResidue L t k) := by
  induction' k with k ih
  · rfl
  · rw [btower, allResTower_succ, threadBranchResidue_coh]
    rw [Nat.mod_eq_of_lt]
    · rw [ih]
    · exact Nat.mod_lt _ (allResModulus_pos L k)

/-- The single explicit branch through `t`, used at every finite depth. -/
noncomputable def threadBranch (L : ℚ⸨X⸩) (t : ZHat) : BranchDatum L where
  Ds := allResModulus L
  b := threadBranchResidue L t
  hDpos := allResModulus_pos L
  hdvd := allResModulus_dvd_succ L
  hcoh := threadBranchResidue_coh L t
  hper := fun k => by
    rw [btower_threadBranchResidue_eq]
    exact allResTower_isFloorPeriod L k _

/-- Re-anchored finite-depth case-A package on the factorial cylinder through `t`.
The witness is exposed as the branch-floor polynomial family on the single branch
`threadBranch (F t) t`, so the same family can be fed to condition (C). -/
theorem caseA_onThread
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (t : ZHat) (hirr : ¬ IsRat (F t)) (J : ℕ) :
    let β := threadBranch (F t) t
    ∃ M : ℕ,
      (∀ j : Fin (J + 1), ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
        realPQ j.1 (a n) =
          ((((bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) : ℚ) : ℝ)) ∧
      (∀ j : Fin (J + 1), ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t M →
        ∃ z : ℤ, (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j : Fin (J + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
        n ∈ ThreadClass t M →
          1 ≤ (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).eval (n : ℚ)) := by
  let D := allResModulus (F t) J
  have hD : 0 < D := allResModulus_pos _ _
  let β := threadBranch (F t) t
  have hDfac : D ∣ D.factorial := Nat.dvd_factorial hD le_rfl
  have hsub0 : ThreadClass t D ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} := by
    intro n hn
    have hh := threadClass_modEq_proj_val t D D hDfac hn
    change n ≡ (ZHat.proj D t).val % D [MOD D]
    exact hh.trans (Nat.mod_modEq (ZHat.proj D t).val D).symm
  obtain ⟨Md, c, K₀, hc, hnd⟩ := β.branch_nondeg hirr J
  obtain ⟨K₇, htrack⟩ := β.branch_tracking hirr J
  set Kbound := max K₀ K₇
  set Nsched : ℕ → ℕ := fun m => (∑ i ∈ Finset.Icc m J, 2 * Md i) + Kbound + 1
  have hbud : ∀ m ≤ J, 2 * Md m < Nsched m := by
    intro m hm
    have hle : 2 * Md m ≤ ∑ i ∈ Finset.Icc m J, 2 * Md i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2 * Md i))
        (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    simp only [Nsched]; omega
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * Md m ≤ Nsched m := by
    intro m hm
    have hsplit : ∑ i ∈ Finset.Icc m J, 2 * Md i
        = (∑ i ∈ Finset.Icc (m + 1) J, 2 * Md i) + 2 * Md m := by
      have hunion : Finset.Icc m J = insert m (Finset.Icc (m + 1) J) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    simp only [Nsched]; omega
  obtain ⟨Mc, hMc⟩ := continuous_cylinder_orderAtLeast F t (Nsched 0)
  let Mf := max D Mc
  have hsubD : ThreadClass t Mf ⊆ ThreadClass t D := ThreadClass.antitone t (le_max_left _ _)
  have hsubC : ThreadClass t Mf ⊆ ThreadClass t Mc := ThreadClass.antitone t (le_max_right _ _)
  have hsub : ThreadClass t Mf ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} :=
    fun n hn => hsub0 (hsubD hn)
  have hagree : ∀ n ∈ ThreadClass t Mf, ∀ k : ℤ, k ≤ (Nsched 0 : ℤ) - 1 →
      (F (ZHat.ofNat n)).coeff k = (F t).coeff k := by
    intro n hn k hk
    specialize hMc (ZHat.ofNat n) (hsubC hn)
    cases hMc with
    | inl hz =>
      have heq : F (ZHat.ofNat n) = F t := sub_eq_zero.mp hz
      rw [heq]
    | inr ho =>
      rw [← sub_eq_zero, ← HahnSeries.coeff_sub]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
  have hgu : GovernsUpToOn ((Nsched 0 : ℤ) - 1) (ThreadClass t Mf) (F t) a :=
    govUpToOn_of_govC_agree F a hgov _ _ _ hagree
  have hstab : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t Mf →
      realPQ m (a n) = (⌊realGaussIter m (pval (F t) ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
    refine formal_stability_i_governs_on_finite _ a (F t) _ J Md Nsched c hc le_rfl
      hgu hbud hsched ?_
    intro m hm
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₀le : K₀ ≤ Nsched 0 - 1 := by simp only [Nsched, Kbound]; omega
    filter_upwards [hnd (Nsched 0 - 1) hK₀le m hm] with n hn hnS
    rw [← hcast]
    exact hn (hsub hnS)
  refine ⟨Mf, ?_, ?_, ?_⟩
  · intro j
    have hNspos : 1 ≤ Nsched 0 := by simp only [Nsched]; omega
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₇le : K₇ ≤ Nsched 0 - 1 := by simp only [Nsched, Kbound]; omega
    filter_upwards [hstab j j.is_le, htrack (Nsched 0 - 1) hK₇le j j.is_le]
      with n hn hn' hnS
    rw [hn hnS, ← bfloorVal_eq_bfloorPoly_eval, ← hcast]
    exact hn' (hsub hnS)
  · intro j n hn1 hnS
    have hclass : n ≡ β.b j [MOD β.Ds j] := β.class_subset j.is_le (hsub hnS)
    obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper j) (β.b j) hn1 hclass
    exact ⟨z, by rw [← bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · intro j hj
    filter_upwards [eventually_one_le_bfloorPoly_on_branch hirr β J j j.is_le hj]
      with n hn hnS
    exact hn (hsub hnS)

/-- Theorem 2.1: irrational local series gives corrected arm A at every depth and
sum-form condition (C), on the cylinder through the given thread. -/
theorem armA'_and_condC_of_govC_of_irrational
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (t : ZHat) (hirr : ¬ IsRat (F t)) :
    (∀ m : ℕ, ArmA' a t m) ∧ CondC a t := by
  let β := threadBranch (F t) t
  constructor
  · intro m
    obtain ⟨M, htrack, hint, hpos⟩ := caseA_onThread F a hgov t hirr m
    exact ⟨M, fun j => bfloorPoly (β.tower j) (β.Ds j) (β.b j),
      htrack, hint, hpos⟩
  · intro B
    obtain ⟨m, hdeg⟩ := branch_degree_growth hirr β B
    obtain ⟨M, htrack, hint, hpos⟩ := caseA_onThread F a hgov t hirr m
    refine ⟨m, M, fun j => bfloorPoly (β.tower j) (β.Ds j) (β.b j),
      htrack, hint, hpos, ?_⟩
    simpa only [Finset.sum_range] using hdeg

/-- Termination at a finite depth gives tracking-free arm B. -/
theorem armB_of_govC_of_termination
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (t : ZHat) (d : ℕ) (hnd : CFNondegThrough (F t) d)
    (hterm : fFract (F t) d = 0) :
    ArmB a t := by
  obtain ⟨P, Q, hQ, h⟩ := terminating_eq_polyExpansion_div (F t) d hnd hterm
  refine ⟨P, Q, hQ, ?_⟩
  intro k
  obtain ⟨M, hM⟩ := continuous_cylinder_orderAtLeast F t (k + 1)
  have h_govern : BigOpowOn (ThreadClass t M) (fun n => a n - pval (F t) k n) (-(k + 1 : ℤ)) := by
    apply QPCF.govUpToOn_of_govC_agree F a hgov (k : ℤ) (ThreadClass t M) (F t)
    · intro n hn j hj
      specialize hM (ZHat.ofNat n) hn
      cases hM <;> simp_all +singlePass [sub_eq_iff_eq_add]
      rw [← sub_eq_zero, ← HahnSeries.coeff_sub]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
    · norm_num
  have h_rational_govern : BigOpowOn (ThreadClass t M) (fun n => pval (F t) k n - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))) (-(k + 1 : ℤ)) := by
    have hh := @ratSeq_governs_expansion P Q hQ k
    obtain ⟨C, hC⟩ := hh
    use C
    filter_upwards [hC] with n hn hn'
    rw [h]
    simpa [abs_sub_comm] using hn
  obtain ⟨C, hC⟩ := BigOpowOn.add h_govern h_rational_govern
  obtain ⟨N, hN⟩ := poly_eval_abs_lower Q hQ
  refine ⟨M, ?_⟩
  filter_upwards [hC, hN.2, Filter.eventually_gt_atTop 0,
    Filter.eventually_gt_atTop ⌈C⌉₊, Filter.eventually_gt_atTop ⌈N⁻¹⌉₊]
      with n hn hn' hn'' hn''' hn''''
  intro hnM
  have hQ_nonzero : Q.eval (n : ℚ) ≠ 0 := by
    contrapose! hn'
    simp [hn']
    exact mul_pos hN.1 (pow_pos (Nat.cast_pos.mpr hn'') _)
  have h_bound : |a n - (P.eval (n : ℚ) : ℚ) / (Q.eval (n : ℚ) : ℚ)| ≤ C * (n : ℝ) ^ (-(k + 1) : ℤ) := by
    convert hn hnM using 1 <;> ring
  have h_final_bound : C * (n : ℝ) ^ (-(k + 1) : ℤ) ≤ (n : ℝ) ^ (-k : ℤ) := by
    norm_num [zpow_add₀, zpow_neg, hn''.ne']
    field_simp
    exact le_of_lt (Nat.lt_of_ceil_lt hn''')
  exact ⟨hQ_nonzero, le_trans h_bound h_final_bound⟩

/-
Theorem 2.2: a rational local series gives arm B, using its least termination
index.
-/
theorem armB_of_govC_of_isRat
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (t : ZHat) (hrat : IsRat (F t)) : ArmB a t := by
  by_contra h_contra;
  -- By definition of `ArmB`, if `ArmB a t` is false, then for all `d`, either `CFNondegThrough (F t) d` is false or `fFract (F t) d` is not zero.
  have h_all : ∀ d, ¬(CFNondegThrough (F t) d ∧ fFract (F t) d = 0) := by
    exact fun d hd => h_contra <| armB_of_govC_of_termination F a hgov t d hd.1 hd.2;
  obtain ⟨d, hd⟩ : ∃ d, fFract (F t) d = 0 := by
    have := (terminates_iff_isRat_uncond).2 hrat; aesop;
  induction' d using Nat.strong_induction_on with d ih;
  exact h_all d ⟨ fun j hj => ih j hj, hd ⟩

/-- Theorem 2.3: every governed sequence satisfies the corrected definition. -/
theorem govC_implies_correctedDef32TR'
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a) :
    CorrectedDef32TR' a := by
  intro t
  by_cases h : IsRat (F t)
  · exact Or.inl (armB_of_govC_of_isRat F a hgov t h)
  · exact Or.inr (armA'_and_condC_of_govC_of_irrational F a hgov t h)

/-- Numbered forward theorem. -/
theorem theorem_6_1_forward_TR'
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a) :
    CorrectedDef32TR' a :=
  govC_implies_correctedDef32TR' F a hgov

/-- Forward inclusion in set form. -/
theorem govGenSubring_subset_SCF_TR' :
    (govGenSubring : Set (ℕ → ℝ)) ⊆ SCF_TR' := by
  intro a ha
  obtain ⟨F, hF⟩ := ha
  exact govC_implies_correctedDef32TR' F a hF

/-
A polynomial which is constant on an infinite thread cylinder has degree zero.
-/
theorem natDegree_eq_zero_of_eventually_eq_const_on_thread
    (t : ZHat) (M : ℕ) (p : Polynomial ℚ) (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      (((p.eval (n : ℚ) : ℚ) : ℝ)) = c) :
    p.natDegree = 0 := by
  obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp h;
  -- Since $p$ is a polynomial with infinitely many roots, it must be the zero polynomial.
  have h_inf_roots : Set.Infinite {n : ℚ | p.eval n = c} := by
    have h_inf_roots : Set.Infinite {n : ℕ | n ≥ N ∧ n ∈ ThreadClass t M} := by
      have := ZHat.frequently_ofNat_proj t M;
      exact Set.infinite_of_forall_exists_gt fun n => by rcases Filter.frequently_atTop.mp this ( n + N + 1 ) with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, ⟨ by linarith, hm₂ ⟩, by linarith ⟩ ;
    exact Set.Infinite.mono ( by aesop ) ( h_inf_roots.image fun n : ℕ => by aesop );
  have h_poly_zero : p - Polynomial.C (Classical.choose (show ∃ q : ℚ, (q : ℝ) = c from by
                                                          obtain ⟨ n, hn ⟩ := h_inf_roots.nonempty; use p.eval n; aesop;)) = 0 := by
                                                          all_goals generalize_proofs at *;
                                                          exact Classical.not_not.1 fun h => h_inf_roots <| Set.Finite.subset ( p - Polynomial.C ( Classical.choose ‹∃ x : ℚ, ( x : ℝ ) = c› ) |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by have := Classical.choose_spec ‹∃ x : ℚ, ( x : ℝ ) = c›; aesop;
  generalize_proofs at *;
  simp_all +decide [ sub_eq_zero ]

/-
Sum-form condition (C) fails for every constant sequence: every tracking
polynomial is pinned to a constant on an infinite cylinder.
-/
theorem not_condC_const (c : ℝ) (t : ZHat) :
    ¬ CondC (fun _ : ℕ => c) t := by
  intro h;
  obtain ⟨ m, M, p, hp₁, hp₂, hp₃, hp₄ ⟩ := h 1;
  -- For every j, tracking says p_j evaluates to c eventually on ThreadClass, so `natDegree_eq_zero_of_eventually_eq_const_on_thread t M (p j) c` gives degree zero.
  have h_deg_zero : ∀ j : Fin (m + 1), (p j).natDegree = 0 := by
    intro j
    have h_eval_const : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M → (((p j).eval (n : ℚ) : ℚ) : ℝ) = realPQ j.1 c := by
      filter_upwards [ hp₁ j ] with n hn hn' using hn hn' ▸ rfl;
    apply natDegree_eq_zero_of_eventually_eq_const_on_thread t M (p j) (realPQ j.1 c);
    exact h_eval_const;
  aesop

/-
A constant sequence can satisfy arm B only when its value is rational.
-/
theorem isRat_of_armB_const (c : ℝ) (t : ZHat)
    (h : ArmB (fun _ : ℕ => c) t) : Irrational c → False := by
  intros h_irr;
  obtain ⟨ P, Q, hQ, h ⟩ := h
  obtain ⟨ M, hM ⟩ := h 1
  generalize_proofs at *; (
  -- Consider the sequence $n_k = t.M ! * k + s$ where $s \equiv t.M ! - t.M ! \pmod{M!}$.
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s < Nat.factorial M ∧ ∀ k : ℕ, (s + k * Nat.factorial M) ∈ ThreadClass t M := by
    use (ZHat.proj M t).val
    generalize_proofs at *; (
    simp +decide [ ThreadClass ];
    simp +decide [ ZHat.ofNat ];
    grind +locals)
  generalize_proofs at *; (
  -- Consider the sequence $n_k = s + k * M!$ where $k \to \infty$.
  have h_seq : Filter.Tendsto (fun k : ℕ => ((P.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ) / ((Q.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds c) := by
    have h_seq : Filter.Tendsto (fun k : ℕ => |c - ((P.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ) / ((Q.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ)|) Filter.atTop (nhds 0) := by
      refine' squeeze_zero_norm' _ _;
      use fun n => ( s + n * M.factorial : ℝ ) ^ ( -1 : ℝ );
      · simp +zetaDelta at *;
        obtain ⟨ a, ha ⟩ := hM; use a; intros b hb; specialize ha ( s + b * M.factorial ) ( by nlinarith ) ( hs.2 b ) ; norm_cast at *; aesop;
      · norm_cast ; norm_num [ Nat.factorial_ne_zero ];
        exact tendsto_inv_atTop_zero.comp <| tendsto_const_nhds.add_atTop <| tendsto_natCast_atTop_atTop.atTop_mul_const ( Nat.cast_pos.mpr <| Nat.factorial_pos _ )
    generalize_proofs at *; (
    rw [ tendsto_iff_norm_sub_tendsto_zero ] ; simpa [ abs_sub_comm ] using h_seq;)
  generalize_proofs at *; (
  -- Consider the limit of the sequence $P(s + k * M!) / Q(s + k * M!)$ as $k \to \infty$.
  by_cases h_deg : P.degree ≤ Q.degree;
  · by_cases h_deg_eq : P.degree = Q.degree;
    · have h_lim : Filter.Tendsto (fun k : ℕ => ((P.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ) / ((Q.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds ((P.leadingCoeff : ℝ) / (Q.leadingCoeff : ℝ))) := by
        have h_lim : Filter.Tendsto (fun x : ℚ => ((P.eval x : ℚ) : ℝ) / ((Q.eval x : ℚ) : ℝ)) Filter.atTop (nhds ((P.leadingCoeff : ℝ) / (Q.leadingCoeff : ℝ))) := by
          convert Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q h_deg_eq using 1
          generalize_proofs at *; (
          norm_num [ tendsto_iff_norm_sub_tendsto_zero ];
          norm_num [ Norm.norm ])
        generalize_proofs at *; (
        exact h_lim.comp <| Filter.tendsto_atTop_mono ( fun k => by norm_cast; nlinarith [ Nat.factorial_pos M ] ) tendsto_natCast_atTop_atTop)
      generalize_proofs at *; (
      exact h_irr ⟨ P.leadingCoeff / Q.leadingCoeff, by push_cast; linarith [ tendsto_nhds_unique h_seq h_lim ] ⟩);
    · have h_lim_zero : Filter.Tendsto (fun k : ℕ => ((P.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ) / ((Q.eval (s + k * Nat.factorial M : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
        have h_lim_zero : Filter.Tendsto (fun x : ℚ => ((P.eval x : ℚ) : ℝ) / ((Q.eval x : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
          convert P.div_tendsto_atTop_zero_of_degree_lt Q _ using 1
          generalize_proofs at *; (
          norm_num [ Metric.tendsto_nhds ]);
          exact lt_of_le_of_ne h_deg h_deg_eq
        generalize_proofs at *; (
        exact h_lim_zero.comp <| Filter.tendsto_atTop_mono ( fun k => by norm_cast; nlinarith [ Nat.factorial_pos M ] ) tendsto_natCast_atTop_atTop)
      generalize_proofs at *; (
      exact h_irr.ne_zero ( tendsto_nhds_unique h_seq h_lim_zero ));
  · have h_lim_inf : Filter.Tendsto (fun x : ℚ => |(P.eval x : ℚ) / (Q.eval x : ℚ)|) Filter.atTop Filter.atTop := by
      have := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt P Q ( lt_of_not_ge h_deg ) ; aesop;
    generalize_proofs at *; (
    have h_lim_inf : Filter.Tendsto (fun k : ℕ => |(P.eval (s + k * Nat.factorial M : ℚ) : ℚ) / (Q.eval (s + k * Nat.factorial M : ℚ) : ℚ)|) Filter.atTop Filter.atTop := by
      exact h_lim_inf.comp <| Filter.tendsto_atTop_mono ( fun k => by norm_cast; nlinarith [ Nat.self_le_factorial M ] ) tendsto_natCast_atTop_atTop
    generalize_proofs at *; (
    convert not_tendsto_atTop_of_tendsto_nhds ( h_seq.abs ) _ using 1
    generalize_proofs at *; (
    rw [ Filter.tendsto_atTop_atTop ] at *;
    exact fun x => by rcases h_lim_inf ( ⌈x⌉₊ : ℚ ) with ⟨ i, hi ⟩ ; exact ⟨ i, fun n hin => le_trans ( Nat.le_ceil _ ) ( mod_cast hi n hin ) ⟩ ;))))))

/-- R3: the constant `√2` sequence is excluded by the corrected definition. -/
theorem sqrt_two_const_not_mem_SCF_TR' :
    (fun _ : ℕ => Real.sqrt 2) ∉ SCF_TR' := by
  intro h
  specialize h (ZHat.ofNat 0)
  rcases h with hB | ⟨hA, hC⟩
  · exact isRat_of_armB_const _ _ hB irrational_sqrt_two
  · exact not_condC_const _ _ hC

end QPCF