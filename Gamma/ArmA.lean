import Gamma.Definitions
import Forward.Part3Germs

/-! # γ₂: arm-A germ engine

The analytic arm-A chain, with every ultrafilter witness retained as a bundled
`BSet`.  Cofinite tails and finite witness intersections are bundled once here.
-/

namespace QPCF.Gamma

open Filter Topology Set
open scoped BigOperators LaurentSeries
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (B : GoverningStructure)

/-- The bundled cofinite tail `{n | M ≤ n}`. -/
def bsetTail (M : ℕ) : BSet B :=
  ⟨{n : ℕ | M ≤ n}, cofinite_mem B (by
    simpa only [Set.compl_setOf, not_le] using Set.finite_Iio M)⟩

/-- Every free `B`-ultrafilter contains every bundled tail. -/
theorem mem_bsetTail (U : gammaRemainder B) (M : ℕ) :
    U.1.Mem (bsetTail B M) := by
  apply U.2
  simpa only [bsetTail, Set.compl_setOf, not_le] using Set.finite_Iio M

/-- A finite intersection of a nonempty `Fin`-indexed family of bundled sets. -/
def bsetIInter : ∀ m : ℕ, (Fin (m + 1) → BSet B) → BSet B
  | 0, f => f 0
  | m + 1, f =>
      let prev := bsetIInter m (fun j => f j.castSucc)
      ⟨prev.1 ∩ (f (Fin.last _)).1, B.inter_mem prev.2 (f (Fin.last _)).2⟩

/-- Membership is preserved by finite bundled intersections. -/
theorem mem_bsetIInter (U : gammaRemainder B) (m : ℕ)
    (f : Fin (m + 1) → BSet B) (hf : ∀ j, U.1.Mem (f j)) :
    U.1.Mem (bsetIInter B m f) := by
  induction m with
  | zero => exact hf 0
  | succ m ih =>
      exact U.1.inter_mem (ih (fun j => f j.castSucc) (fun j => hf _)) (hf _)

/-- The bundled finite intersection is contained in each component. -/
theorem bsetIInter_subset (m : ℕ) (f : Fin (m + 1) → BSet B)
    (j : Fin (m + 1)) : (bsetIInter B m f).1 ⊆ (f j).1 := by
  induction m with
  | zero =>
      rw [Fin.fin_one_eq_zero j]
      exact Set.Subset.rfl
  | succ m ih =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact Set.inter_subset_right
      · exact Set.Subset.trans Set.inter_subset_left (ih (fun k => f k.castSucc) i)

/-- The canonical depth-`j` polynomial supplied by arm A. -/
noncomputable def gammaCanonicalPQ (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (j : ℕ) : Polynomial ℚ :=
  let p := Classical.choose (Classical.choose_spec (hA j)).2
  p ⟨j, Nat.lt_succ_self j⟩

/-- Every finite canonical initial segment is tracked on one bundled member. -/
theorem gamma_canonical_tracking (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) :
    ∃ S : BSet B, U.1.Mem S ∧
      (∀ j ≤ m, ∀ᶠ n in atTop, n ∈ S.1 →
        QPCF.realPQ j (a n) = (((gammaCanonicalPQ B a U hA j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j ≤ m, ∀ n ∈ S.1, 1 ≤ n →
        ∃ z : ℤ, (gammaCanonicalPQ B a U hA j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j ≤ m, 1 ≤ j → ∀ᶠ n in atTop,
        n ∈ S.1 → 1 ≤ (gammaCanonicalPQ B a U hA j).eval (n : ℚ)) := by
  let f : Fin (m + 1) → BSet B := fun j => Classical.choose (hA j.1)
  refine ⟨bsetIInter B m f, mem_bsetIInter B U m f ?_, ?_, ?_, ?_⟩
  · intro j
    exact (Classical.choose_spec (hA j.1)).1
  · intro j hj
    let i : Fin (m + 1) := ⟨j, by omega⟩
    have hsub := bsetIInter_subset B m f i
    let p := Classical.choose (Classical.choose_spec (hA j)).2
    have hp := (Classical.choose_spec (Classical.choose_spec (hA j)).2).1
    have hint := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.1
    have hpos := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.2
    have hcanon : p (Fin.last j) = gammaCanonicalPQ B a U hA j := by
      unfold p gammaCanonicalPQ
      congr 1
    filter_upwards [hp (Fin.last j)] with n hn
    intro hnS
    rw [← hcanon]
    exact hn (hsub hnS)
  · intro j hj n hnS hn1
    let i : Fin (m + 1) := ⟨j, by omega⟩
    have hsub := bsetIInter_subset B m f i
    let p := Classical.choose (Classical.choose_spec (hA j)).2
    have hp := (Classical.choose_spec (Classical.choose_spec (hA j)).2).1
    have hint := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.1
    have hpos := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.2
    have hcanon : p (Fin.last j) = gammaCanonicalPQ B a U hA j := by
      unfold p gammaCanonicalPQ
      congr 1
    rw [← hcanon]
    exact hint (Fin.last j) n (hsub hnS) hn1
  · intro j hj hjpos
    let i : Fin (m + 1) := ⟨j, by omega⟩
    have hsub := bsetIInter_subset B m f i
    let p := Classical.choose (Classical.choose_spec (hA j)).2
    have hp := (Classical.choose_spec (Classical.choose_spec (hA j)).2).1
    have hint := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.1
    have hpos := (Classical.choose_spec (Classical.choose_spec (hA j)).2).2.2
    have hcanon : p (Fin.last j) = gammaCanonicalPQ B a U hA j := by
      unfold p gammaCanonicalPQ
      congr 1
    filter_upwards [hpos (Fin.last j) hjpos] with n hn
    intro hnS
    rw [← hcanon]
    exact hn (hsub hnS)

/-- Positive leading coefficients at positive depth. -/
theorem gamma_canonical_leadingCoeff_pos (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (j : ℕ) (hj : 1 ≤ j) :
    0 < (gammaCanonicalPQ B a U hA j).leadingCoeff := by
  obtain ⟨S, hS₁, hS₂, hS₃, hS₄⟩ := gamma_canonical_tracking B a U hA j
  by_cases hnonpos : (gammaCanonicalPQ B a U hA j).leadingCoeff ≤ 0
  · have hpoly : ∀ᶠ n : ℕ in atTop, (gammaCanonicalPQ B a U hA j).eval (n : ℚ) ≤ 0 := by
      by_cases hdeg : (gammaCanonicalPQ B a U hA j).natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hnonpos ⊢
        aesop
      · have ht : Tendsto (fun x : ℚ => (gammaCanonicalPQ B a U hA j).eval x)
            atTop atBot := by
          rw [Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos]
          exact ⟨Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg), hnonpos⟩
        exact (ht.eventually (Filter.eventually_le_atBot 0)).natCast_atTop
    have hcontra : ∀ᶠ n : ℕ in atTop, n ∈ S.1 → False := by
      filter_upwards [hS₄ j le_rfl hj, hpoly] with n hn₁ hn₂ hnS
      linarith [hn₁ hnS]
    have hfinite : S.1.Finite := by
      exact Set.finite_iff_bddAbove.mpr (by
        rcases Filter.eventually_atTop.mp hcontra with ⟨N, hN⟩
        exact ⟨N, fun n hn => not_lt.mp fun hc => hN n hc.le hn⟩)
    exact False.elim (hfinite.not_infinite (mem_infinite B U S hS₁))
  · exact not_le.mp hnonpos

/-- Exact denominator degree for canonical continuants. -/
theorem gamma_continuant_denominator_degree (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) :
    0 < (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).leadingCoeff ∧
      (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree =
        ∑ j ∈ Finset.range m, (gammaCanonicalPQ B a U hA (j + 1)).natDegree := by
  exact QPCF.polyContDen_natDegree_of_leadingCoeff_pos _
    (gamma_canonical_leadingCoeff_pos B a U hA) m

/-- Condition (C) makes canonical denominator degrees unbounded. -/
theorem gamma_continuant_denominator_degree_unbounded (a : ℕ → ℝ)
    (U : gammaRemainder B) (hA : ∀ m, ArmAGamma B a U m)
    (hCond : CondCGamma B a U) (D : ℕ) :
    ∃ m, D ≤ (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree := by
  obtain ⟨m, S, hS, p, hp₁, hp₂, hp₃, hp₄⟩ :=
    hCond (D + (gammaCanonicalPQ B a U hA 0).natDegree + 1)
  have hp_eq : p = fun j => gammaCanonicalPQ B a U hA j.val := by
    obtain ⟨S', hS', hp₁', hp₂', hp₃'⟩ := gamma_canonical_tracking B a U hA m
    apply armAGamma_polynomial_canonical B hS hS'
    · exact hp₁
    · exact fun j => hp₁' _ j.is_le
  have hdeg := gamma_continuant_denominator_degree B a U hA m
  simp_all +decide [Finset.sum_range, Fin.sum_univ_succ]
  grind

/-- Canonical formal convergents. -/
noncomputable def gammaArmAConvergent (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) : ℚ⸨X⸩ :=
  QPCF.polyExpansion (QPCF.polyContNum (gammaCanonicalPQ B a U hA) (m + 1)) *
    (QPCF.polyExpansion (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)))⁻¹

/-- Consecutive canonical convergents agree below the denominator-degree bound. -/
theorem gamma_consecutive_coeff_eq (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) (i : ℤ)
    (hi : i < (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree +
      (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 2)).natDegree) :
    (gammaArmAConvergent B a U hA (m + 1)).coeff i =
      (gammaArmAConvergent B a U hA m).coeff i := by
  -- By definition of `gammaArmAConvergent B`, we know that the coefficients of the Laurent series expansions of the numerators and denominators are equal.
  have h_coeff : (gammaArmAConvergent B a U hA (m + 1) - gammaArmAConvergent B a U hA m).coeff i = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order;
    rw [ show gammaArmAConvergent B a U hA ( m + 1 ) - gammaArmAConvergent B a U hA m = ( gammaArmAConvergent B a U hA ( m + 1 ) - gammaArmAConvergent B a U hA m ) from rfl ] ; rw [ show gammaArmAConvergent B a U hA ( m + 1 ) - gammaArmAConvergent B a U hA m = ( polyExpansion ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) ) * polyExpansion ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 2 ) ) ) ⁻¹ * ( - ( -1 ) ^ ( m + 1 ) ) from ?_ ] ;
    · rw [ HahnSeries.order_mul ] ; norm_num;
      · rw [ HahnSeries.order_mul ];
        · rw [ QPCF.order_laurent_inv, QPCF.order_laurent_inv ];
          · rw [ QPCF.polyExpansion_order, QPCF.polyExpansion_order ];
            · linarith;
            · exact fun h => by have := gamma_continuant_denominator_degree B a U hA m; aesop;
            · have := gamma_continuant_denominator_degree B a U hA ( m + 1 ) ; aesop;
          · intro h; have := gamma_continuant_denominator_degree B a U hA m; simp_all +decide [ QPCF.polyExpansion_order ] ;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ QPCF.polyExpansion ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range m, ( gammaCanonicalPQ B a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ HahnSeries.coeff_single ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
          · intro h; have := gamma_continuant_denominator_degree B a U hA ( m + 1 ) ; simp_all +decide ;
            rw [ polyExpansion ] at h;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 2 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( gammaCanonicalPQ B a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
        · simp +zetaDelta at *;
          intro h; have := gamma_continuant_denominator_degree B a U hA ( m + 1 ) ; simp_all +decide ;
          unfold polyExpansion at h; simp_all +decide [ Polynomial.ext_iff ] ;
          replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( gammaCanonicalPQ B a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · exact inv_ne_zero ( polyExpansion_ne_zero _ ( by
            exact fun h => by have := gamma_continuant_denominator_degree B a U hA m; aesop; ) );
      · simp +zetaDelta at *;
        constructor <;> intro h <;> have := gamma_continuant_denominator_degree B a U hA ( m + 1 ) <;> simp_all +decide [ polyExpansion ];
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( gammaCanonicalPQ B a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          have := gamma_continuant_denominator_degree B a U hA m; simp_all +decide [ polyContDen ] ;
      · norm_num;
    · unfold gammaArmAConvergent;
      field_simp;
      rw [ div_sub_div ];
      · rw [ ← neg_div, ← neg_sub ];
        congr 1;
        convert congr_arg Neg.neg ( congr_arg ( fun x : Polynomial ℚ => polyExpansion x ) ( part3_continuant_determinant ( gammaCanonicalPQ B a U hA ) m ) ) using 1 ; ring;
        · rw [ ← part3_polyExpansion_mul, ← part3_polyExpansion_mul, ← part3_polyExpansion_neg, ← part3_polyExpansion_add ] ; ring;
          rw [ ← part3_polyExpansion_neg ] ; ring;
        · induction m + 1 <;> simp_all +decide [ pow_succ' ];
          · unfold polyExpansion; norm_num;
          · rw [ ← part3_polyExpansion_neg ] ; ring;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 + 1 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := gamma_continuant_denominator_degree B a U hA ( m + 1 ) ; aesop;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := gamma_continuant_denominator_degree B a U hA m; aesop;
  simp_all +decide [ sub_eq_iff_eq_add ]

/-
Condition-(C) gives eventual coefficient agreement of all deep convergents.
-/

theorem gamma_convergents_eventually_coeff_eq (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) (D : ℤ) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ i < D,
      (gammaArmAConvergent B a U hA m).coeff i =
        (gammaArmAConvergent B a U hA n).coeff i := by
  -- Choose M from gamma_continuant_denominator_degree_unbounded B for Int.toNat D + 1.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, (polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree ≥ Int.toNat D + 1 ∧ (polyContDen (gammaCanonicalPQ B a U hA) (n + 1)).natDegree ≥ Int.toNat D + 1 := by
    obtain ⟨ M, hM ⟩ := gamma_continuant_denominator_degree_unbounded B a U hA hCond ( Int.toNat D + 1 );
    refine' ⟨ M, fun m hm n hn => ⟨ _, _ ⟩ ⟩ <;> induction hm <;> induction hn <;> simp_all +decide [ Finset.sum_range_succ ];
    · rw [ gamma_continuant_denominator_degree B _ _ _ _ |>.2 ] at *;
      exact lt_of_lt_of_le ‹_› ( Finset.sum_le_sum_of_subset ( Finset.range_mono ( Nat.le_succ _ ) ) );
    · rename_i k hk ih;
      have := gamma_continuant_denominator_degree B a U hA ( k + 1 ) ; simp_all +decide [ Finset.sum_range_succ ] ;
      have := gamma_continuant_denominator_degree B a U hA k; simp_all +decide [ Finset.sum_range_succ ] ; linarith;
  use M;
  intros m hm n hn i hi
  have h_telescope : ∀ k ≥ M, (gammaArmAConvergent B a U hA (k + 1)).coeff i = (gammaArmAConvergent B a U hA k).coeff i := by
    intros k hk
    apply gamma_consecutive_coeff_eq B a U hA k i (by
    grind);
  induction' hm with m hm ih generalizing n <;> induction' hn with n hn ih' <;> simp_all +decide [ Nat.succ_eq_add_one ];
  exact ih M le_rfl

/-- The canonical arm-A convergents are Cauchy in the Laurent valuation. -/

theorem gamma_germ_limit_cauchy (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) :
    CauchySeq (gammaArmAConvergent B a U hA) := by
  rw [ cauchySeq_iff ];
  intro V hV;
  obtain ⟨γ, hγ⟩ : ∃ γ : WithZero (Multiplicative ℤ), 0 < γ ∧ ∀ p q : ℚ⸨X⸩, Valued.v (q - p) < γ → (p, q) ∈ V := by
    rcases hV with ⟨ U, hU, hU' ⟩;
    rw [ Valued.mem_nhds ] at hU;
    obtain ⟨ γ, hγ ⟩ := hU;
    refine' ⟨ γ, _, _ ⟩ <;> simp_all +decide [ Set.subset_def ];
  obtain ⟨D, hD⟩ : ∃ D : ℤ, γ > WithZero.exp D := by
    cases γ ; aesop;
    rename_i x; use x.toAdd - 1; simp +decide [ WithZero.exp ] ;
  obtain ⟨ M, hM ⟩ := gamma_convergents_eventually_coeff_eq B a U hA hCond ( -D );
  use M;
  intro k hk l hl
  have h_val : Valued.v (gammaArmAConvergent B a U hA l - gammaArmAConvergent B a U hA k) ≤ WithZero.exp (-(-D)) := by
    rw [ LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ];
    intro n hn; specialize hM l hl k hk n hn; aesop;
  exact hγ.2 _ _ ( lt_of_le_of_lt h_val ( by simpa using hD ) )

/-
Completeness supplies the genuine arm-A germ limit.
-/

theorem gamma_germ_limit (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) :
    ∃ g : ℚ⸨X⸩, Tendsto (gammaArmAConvergent B a U hA) atTop (𝓝 g) := by
  convert cauchySeq_tendsto_of_complete (gamma_germ_limit_cauchy B a U hA hCond)

/-- The canonical γ arm-A germ. -/
noncomputable def gammaArmAGerm (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) : ℚ⸨X⸩ :=
  Classical.choose (gamma_germ_limit B a U hA hCond)

/-- The arm-A limit agrees coefficientwise with all sufficiently deep convergents. -/
theorem gamma_germ_eventually_coeff_eq (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) (D : ℤ) :
    ∃ M, ∀ m ≥ M, ∀ i < D,
      (gammaArmAGerm B a U hA hCond).coeff i =
        (gammaArmAConvergent B a U hA m).coeff i := by
  obtain ⟨ M, hM ⟩ := gamma_convergents_eventually_coeff_eq B a U hA hCond D;
  use M;
  intro m hm i hi;
  convert tendsto_nhds_unique ( LaurentSeries.uniformContinuous_coeff i |> UniformContinuous.continuous |> Continuous.continuousAt |> fun h => h.tendsto.comp ( Classical.choose_spec ( gamma_germ_limit B a U hA hCond ) ) ) _ using 1;
  exact tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ge_atTop M ] with n hn; rw [ Function.comp_apply, hM n hn m hm i hi ] )

/-
Real convergent error on a member of `U`, using tracking through depth `m+1`.
-/

theorem gamma_real_convergent_error (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) :
    ∃ S : BSet B, U.1.Mem S ∧ ∀ᶠ n in atTop, n ∈ S.1 →
      |a n -
        (((QPCF.polyContNum (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) /
        (((QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ)| ≤
      1 / ((((QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).eval
        (n : ℚ) : ℚ) : ℝ) ^ 2) := by
  obtain ⟨ S, hS₁, hS₂ ⟩ := gamma_canonical_tracking B a U hA m.succ;
  refine' ⟨ S, hS₁, _ ⟩;
  have h_pos : ∀ᶠ n in atTop, n ∈ S.1 → ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ realPQ j (a n) := by
    have h_pos : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ᶠ n in atTop, n ∈ S.1 → 1 ≤ realPQ j (a n) := by
      intros j hj₁ hj₂;
      filter_upwards [ hS₂.2.2 j hj₂ hj₁, hS₂.1 j hj₂ ] with n hn₁ hn₂ using fun hn₃ => by rw [ hn₂ hn₃ ] ; exact_mod_cast hn₁ hn₃;
    rw [ Filter.eventually_atTop ] at *;
    choose! N hN using fun j hj₁ hj₂ => Filter.eventually_atTop.mp ( h_pos j hj₁ hj₂ );
    exact ⟨ Finset.sup ( Finset.Icc 1 ( m + 1 ) ) N, fun n hn hn' j hj₁ hj₂ => hN j hj₁ hj₂ n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Icc.mpr ⟨ hj₁, hj₂ ⟩ ) ) hn ) hn' ⟩;
  have h_cont_num_den : ∀ᶠ n in atTop, n ∈ S.1 → contNum (fun j => realPQ j (a n)) (m + 1) = (polyContNum (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ) ∧ contDen (fun j => realPQ j (a n)) (m + 1) = (polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ) := by
    have h_cont_num_den : ∀ᶠ n in atTop, n ∈ S.1 → ∀ j ≤ m + 1, realPQ j (a n) = (gammaCanonicalPQ B a U hA j).eval (n : ℚ) := by
      simp +zetaDelta at *;
      choose! N hN using hS₂.1;
      exact ⟨ Finset.sup ( Finset.Iic ( m + 1 ) ) N, fun n hn hn' j hj => hN j hj n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Iic.mpr hj ) ) hn ) hn' ⟩;
    filter_upwards [ h_cont_num_den, h_pos ] with n hn hn';
    grind +suggestions;
  filter_upwards [ h_pos, h_cont_num_den ] with n hn hn';
  grind +suggestions

/-
A canonical convergent governs through every order below twice its denominator
 degree, on a set selected by `U`.
-/

theorem gamma_convergent_governs_to_degree (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (m : ℕ) (N : ℤ)
    (hN : N + 1 ≤ 2 *
      (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree) :
    ∃ S : BSet B, U.1.Mem S ∧ ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S.1 →
      |a n - QPCF.pval (gammaArmAConvergent B a U hA m) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
  obtain ⟨ S₁, hS₁, hS₁' ⟩ := gamma_real_convergent_error B a U hA m;
  have := @QPCF.ratSeq_governs_expansion;
  obtain ⟨ C₁, hC₁ ⟩ := this ( polyContNum ( gammaCanonicalPQ B a U hA ) ( m + 1 ) ) ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) ) ( by
    exact ne_of_apply_ne Polynomial.leadingCoeff ( by have := gamma_continuant_denominator_degree B a U hA m; aesop ) ) N;
  -- By `poly_eval_abs_lower`, there exists a constant `C₂` such that for large `n`, the denominator evaluation is bounded below by `C₂ * n^degree`.
  obtain ⟨ C₂, hC₂ ⟩ := QPCF.poly_eval_abs_lower ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) ) ( by
    exact ne_of_apply_ne Polynomial.leadingCoeff ( by simpa using ne_of_gt ( gamma_continuant_denominator_degree B a U hA m |>.1 ) ) );
  -- By `poly_eval_abs_lower`, there exists a constant `C₃` such that for large `n`, the denominator evaluation is bounded below by `C₃ * n^degree`.
  obtain ⟨ C₃, hC₃ ⟩ : ∃ C₃ : ℝ, ∀ᶠ n : ℕ in atTop, 1 / |(polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ)| ≤ C₃ * (n : ℝ) ^ (-(polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree : ℤ) := by
    use 1 / C₂;
    filter_upwards [ hC₂.2, Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_neg, zpow_ofNat ];
    rw [ ← mul_inv ] ; gcongr;
    exact mul_pos hC₂.1 ( pow_pos ( Nat.cast_pos.mpr hn' ) _ );
  obtain ⟨ C₄, hC₄ ⟩ : ∃ C₄ : ℝ, ∀ᶠ n : ℕ in atTop, 1 / |(polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).eval (n : ℚ)| ^ 2 ≤ C₄ * (n : ℝ) ^ (-(N + 1) : ℤ) := by
    use C₃^2;
    filter_upwards [ hC₃, Filter.eventually_gt_atTop 0 ] with n hn hn';
    refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( mod_cast hn' ) ( show - ( N + 1 ) ≥ -2 * ( polyContDen ( gammaCanonicalPQ B a U hA ) ( m + 1 ) |> Polynomial.natDegree ) by linarith ) ) ( sq_nonneg _ ) );
    convert pow_le_pow_left₀ ( by positivity ) hn 2 using 1 <;> ring;
    group;
  refine' ⟨ S₁, hS₁, C₁ + C₄, _ ⟩;
  filter_upwards [ hS₁', hC₁, hC₄ ] with n hn₁ hn₂ hn₃ hn₄;
  simp_all +decide [ gammaArmAConvergent ];
  exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ], by linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ] ⟩

/-
Arm A governance of the condition-(C) germ, with a fresh `U`-set per order.
-/

theorem gamma_armA_germ_governs (a : ℕ → ℝ) (U : gammaRemainder B)
    (hA : ∀ m, ArmAGamma B a U m) (hCond : CondCGamma B a U) :
    GovAtGamma B U (gammaArmAGerm B a U hA hCond) a := by
  intro N
  obtain ⟨m, hm⟩ := gamma_continuant_denominator_degree_unbounded B a U hA hCond
    ((N.toNat + 1) * 2)
  obtain ⟨mg, hmg⟩ := gamma_germ_eventually_coeff_eq B a U hA hCond (N + 1)
  obtain ⟨S, hS, C, hC⟩ := gamma_convergent_governs_to_degree B a U hA
    (max m mg) N (by
      have hdeg :
          (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (max m mg + 1)).natDegree ≥
            (QPCF.polyContDen (gammaCanonicalPQ B a U hA) (m + 1)).natDegree := by
        rw [(gamma_continuant_denominator_degree B a U hA (max m mg)).2,
          (gamma_continuant_denominator_degree B a U hA m).2]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
      bv_omega)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
  let T : BSet B :=
    ⟨S.1 ∩ (bsetTail B M).1, B.inter_mem S.2 (bsetTail B M).2⟩
  refine ⟨C, T, U.1.inter_mem hS (mem_bsetTail B U M), ?_⟩
  rintro n ⟨hnS, hnM⟩ hn1
  have hb := hM n hnM hnS
  have hcoeff := hmg (max m mg) (le_max_right m mg)
  convert hb using 2
  unfold QPCF.pval
  simp +decide [Finset.sum_range_succ', hcoeff]
  exact finsum_congr fun k => by aesop

end QPCF.Gamma
