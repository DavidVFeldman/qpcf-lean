import Beta.Definitions
import Forward.Part3Germs

/-!
# β₃: germs over free ultrafilters

The constructions here are the ultrafilter-set form of the certified thread germ
engines.  Witness sets are selected separately at every depth or order.
-/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The canonical depth-`j` polynomial supplied by arm A at `U`. -/
noncomputable def betaCanonicalPQ (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (j : ℕ) : Polynomial ℚ :=
  let p := Classical.choose (Classical.choose_spec (hA j)).2
  p ⟨j, Nat.lt_succ_self j⟩

/-
Every finite canonical initial segment is tracked on one member of `U`.
This is the ultrafilter-directed form of canonical tracking; canonicity is exactly
`armAU_polynomial_canonical`.
-/
theorem beta_canonical_tracking (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (m : ℕ) :
    ∃ S : Set ℕ, S ∈ U.1 ∧
      (∀ j ≤ m, ∀ᶠ n in atTop, n ∈ S →
        realPQ j (a n) = (((betaCanonicalPQ a U hA j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j ≤ m, ∀ n ∈ S, 1 ≤ n →
        ∃ z : ℤ, (betaCanonicalPQ a U hA j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j ≤ m, 1 ≤ j → ∀ᶠ n in atTop,
        n ∈ S → 1 ≤ (betaCanonicalPQ a U hA j).eval (n : ℚ)) := by
  obtain ⟨S, hS₁, hS₂⟩ := hA m;
  use S ∩ ⋂ j ∈ Finset.range (m + 1), Classical.choose ( hA j );
  refine' ⟨ _, _, _, _ ⟩;
  · refine' Filter.inter_mem hS₁ _;
    have h_inter : ∀ j ∈ Finset.range (m + 1), Classical.choose (hA j) ∈ U.1 := by
      exact fun j hj => Classical.choose_spec ( hA j ) |>.1;
    convert Filter.biInter_mem ( Finset.finite_toSet ( Finset.range ( m + 1 ) ) ) |>.2 h_inter using 1;
  · intro j hj;
    have := Classical.choose_spec ( hA j );
    have := this.2.choose_spec.1 ⟨ j, Nat.lt_succ_self j ⟩;
    filter_upwards [ this ] with n hn hn' using hn ( Set.mem_iInter₂.mp hn'.2 j ( Finset.mem_range.mpr ( by linarith ) ) );
  · intro j hj n hn hn';
    have := Classical.choose_spec ( Classical.choose_spec ( hA j ) |>.2 );
    exact this.2.1 ⟨ j, Nat.lt_succ_self j ⟩ n ( Set.mem_iInter₂.mp hn.2 j ( Finset.mem_range.mpr ( by linarith ) ) ) hn';
  · intro j hj₁ hj₂;
    have := Classical.choose_spec ( Classical.choose_spec ( hA j ) |>.2 );
    filter_upwards [ this.2.2 ⟨ j, by linarith ⟩ hj₂ ] with n hn hn' using hn ( Set.mem_iInter₂.mp hn'.2 j ( Finset.mem_range.mpr ( by linarith ) ) )

/-
Positive leading coefficients at positive depth; constant stretches are allowed.
-/
theorem beta_canonical_leadingCoeff_pos (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (j : ℕ) (hj : 1 ≤ j) :
    0 < (betaCanonicalPQ a U hA j).leadingCoeff := by
  obtain ⟨ S, hS₁, hS₂, hS₃, hS₄ ⟩ := beta_canonical_tracking a U hA j;
  by_cases h_leadingCoeff_nonpos : (betaCanonicalPQ a U hA j).leadingCoeff ≤ 0;
  · have h_poly_tendsto_neg_infty : ∀ᶠ n : ℕ in atTop, (betaCanonicalPQ a U hA j).eval (n : ℚ) ≤ 0 := by
      by_cases h_deg : (betaCanonicalPQ a U hA j).natDegree = 0;
      · rw [ Polynomial.eq_C_of_natDegree_eq_zero h_deg ] at h_leadingCoeff_nonpos ⊢; aesop;
      · have h_poly_tendsto_neg_infty : Filter.Tendsto (fun x : ℚ => (betaCanonicalPQ a U hA j).eval x) Filter.atTop Filter.atBot := by
          rw [ Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos ];
          exact ⟨ Polynomial.natDegree_pos_iff_degree_pos.mp ( Nat.pos_of_ne_zero h_deg ), h_leadingCoeff_nonpos ⟩;
        exact h_poly_tendsto_neg_infty.eventually ( Filter.eventually_le_atBot 0 ) |> fun h => h.natCast_atTop;
    have h_contradiction : ∀ᶠ n : ℕ in atTop, n ∈ S → 1 ≤ (betaCanonicalPQ a U hA j).eval (n : ℚ) ∧ (betaCanonicalPQ a U hA j).eval (n : ℚ) ≤ 0 := by
      filter_upwards [ hS₄ j le_rfl hj, h_poly_tendsto_neg_infty ] with n hn₁ hn₂ using fun hn₃ => ⟨ hn₁ hn₃, hn₂ ⟩;
    have h_contradiction : ∀ᶠ n : ℕ in atTop, n ∈ S → False := by
      filter_upwards [ h_contradiction ] with n hn hn' using by linarith [ hn hn' ] ;
    have h_contradiction : Set.Finite S := by
      exact Set.finite_iff_bddAbove.mpr ( by rcases Filter.eventually_atTop.mp h_contradiction with ⟨ N, hN ⟩ ; exact ⟨ N, fun n hn => not_lt.1 fun contra => hN n contra.le hn ⟩ );
    exact False.elim <| h_contradiction.not_infinite <| QPCF.Beta.mem_infinite U hS₁;
  · exact not_le.mp h_leadingCoeff_nonpos

/-- Exact denominator degree, including constant partial-quotient stretches. -/
theorem beta_continuant_denominator_degree (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (m : ℕ) :
    0 < (polyContDen (betaCanonicalPQ a U hA) (m + 1)).leadingCoeff ∧
      (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree =
        ∑ j ∈ Finset.range m, (betaCanonicalPQ a U hA (j + 1)).natDegree := by
  exact polyContDen_natDegree_of_leadingCoeff_pos _
    (beta_canonical_leadingCoeff_pos a U hA) m

/-
Condition (C), not depth alone, drives denominator degrees to infinity.
-/
theorem beta_continuant_denominator_degree_unbounded (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) (B : ℕ) :
    ∃ m, B ≤ (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree := by
  obtain ⟨ m, S, hS, p, hp₁, hp₂, hp₃, hp₄ ⟩ := hC ( B + ( betaCanonicalPQ a U hA 0 |> Polynomial.natDegree ) + 1 );
  -- By armAU_polynomial_canonical, p equals betaCanonicalPQ.
  have hp_eq_betaCanonicalPQ : p = (fun j => betaCanonicalPQ a U hA j.val) := by
    have := beta_canonical_tracking a U hA m;
    obtain ⟨ S', hS', hp₁', hp₂', hp₃' ⟩ := this;
    apply QPCF.Beta.armAU_polynomial_canonical hS hS';
    exact hp₁;
    exact fun j => hp₁' _ ( Fin.is_le _ );
  have := beta_continuant_denominator_degree a U hA m; simp_all +decide [ Finset.sum_range, Fin.sum_univ_succ ] ;
  grind

/-- Canonical formal convergents. -/
noncomputable def betaArmAConvergent (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (m : ℕ) : ℚ⸨X⸩ :=
  polyExpansion (polyContNum (betaCanonicalPQ a U hA) (m + 1)) *
    (polyExpansion (polyContDen (betaCanonicalPQ a U hA) (m + 1)))⁻¹

/-- Consecutive convergents agree below twice the denominator degree. -/
theorem beta_consecutive_coeff_eq
    (a : ℕ → ℝ) (U : Remainder) (hA : ∀ m, ArmAU a U m) (m : ℕ) (i : ℤ)
    (hi : i < (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree +
      (polyContDen (betaCanonicalPQ a U hA) (m + 2)).natDegree) :
    (betaArmAConvergent a U hA (m + 1)).coeff i =
      (betaArmAConvergent a U hA m).coeff i := by
  -- By definition of `betaArmAConvergent`, we know that the coefficients of the Laurent series expansions of the numerators and denominators are equal.
  have h_coeff : (betaArmAConvergent a U hA (m + 1) - betaArmAConvergent a U hA m).coeff i = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order;
    rw [ show betaArmAConvergent a U hA ( m + 1 ) - betaArmAConvergent a U hA m = ( betaArmAConvergent a U hA ( m + 1 ) - betaArmAConvergent a U hA m ) from rfl ] ; rw [ show betaArmAConvergent a U hA ( m + 1 ) - betaArmAConvergent a U hA m = ( polyExpansion ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) ) * polyExpansion ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 2 ) ) ) ⁻¹ * ( - ( -1 ) ^ ( m + 1 ) ) from ?_ ] ;
    · rw [ HahnSeries.order_mul ] ; norm_num;
      · rw [ HahnSeries.order_mul ];
        · rw [ QPCF.order_laurent_inv, QPCF.order_laurent_inv ];
          · rw [ QPCF.polyExpansion_order, QPCF.polyExpansion_order ];
            · linarith;
            · exact fun h => by have := beta_continuant_denominator_degree a U hA m; aesop;
            · have := beta_continuant_denominator_degree a U hA ( m + 1 ) ; aesop;
          · intro h; have := beta_continuant_denominator_degree a U hA m; simp_all +decide [ QPCF.polyExpansion_order ] ;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ QPCF.polyExpansion ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range m, ( betaCanonicalPQ a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ HahnSeries.coeff_single ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
          · intro h; have := beta_continuant_denominator_degree a U hA ( m + 1 ) ; simp_all +decide ;
            rw [ polyExpansion ] at h;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 2 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( betaCanonicalPQ a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
        · simp +zetaDelta at *;
          intro h; have := beta_continuant_denominator_degree a U hA ( m + 1 ) ; simp_all +decide ;
          unfold polyExpansion at h; simp_all +decide [ Polynomial.ext_iff ] ;
          replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( betaCanonicalPQ a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · exact inv_ne_zero ( polyExpansion_ne_zero _ ( by
            exact fun h => by have := beta_continuant_denominator_degree a U hA m; aesop; ) );
      · simp +zetaDelta at *;
        constructor <;> intro h <;> have := beta_continuant_denominator_degree a U hA ( m + 1 ) <;> simp_all +decide [ polyExpansion ];
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( betaCanonicalPQ a U hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          have := beta_continuant_denominator_degree a U hA m; simp_all +decide [ polyContDen ] ;
      · norm_num;
    · unfold betaArmAConvergent;
      field_simp;
      rw [ div_sub_div ];
      · rw [ ← neg_div, ← neg_sub ];
        congr 1;
        convert congr_arg Neg.neg ( congr_arg ( fun x : Polynomial ℚ => polyExpansion x ) ( part3_continuant_determinant ( betaCanonicalPQ a U hA ) m ) ) using 1 ; ring;
        · rw [ ← part3_polyExpansion_mul, ← part3_polyExpansion_mul, ← part3_polyExpansion_neg, ← part3_polyExpansion_add ] ; ring;
          rw [ ← part3_polyExpansion_neg ] ; ring;
        · induction m + 1 <;> simp_all +decide [ pow_succ' ];
          · unfold polyExpansion; norm_num;
          · rw [ ← part3_polyExpansion_neg ] ; ring;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 + 1 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := beta_continuant_denominator_degree a U hA ( m + 1 ) ; aesop;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := beta_continuant_denominator_degree a U hA m; aesop;
  simp_all +decide [ sub_eq_iff_eq_add ]

/-
Condition-(C) gives eventual coefficient agreement of all deep convergents.
-/
theorem beta_convergents_eventually_coeff_eq (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) (D : ℤ) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ i < D,
      (betaArmAConvergent a U hA m).coeff i =
        (betaArmAConvergent a U hA n).coeff i := by
  -- Choose M from beta_continuant_denominator_degree_unbounded for Int.toNat D + 1.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree ≥ Int.toNat D + 1 ∧ (polyContDen (betaCanonicalPQ a U hA) (n + 1)).natDegree ≥ Int.toNat D + 1 := by
    obtain ⟨ M, hM ⟩ := beta_continuant_denominator_degree_unbounded a U hA hC ( Int.toNat D + 1 );
    refine' ⟨ M, fun m hm n hn => ⟨ _, _ ⟩ ⟩ <;> induction hm <;> induction hn <;> simp_all +decide [ Finset.sum_range_succ ];
    · rw [ beta_continuant_denominator_degree _ _ _ _ |>.2 ] at *;
      exact lt_of_lt_of_le ‹_› ( Finset.sum_le_sum_of_subset ( Finset.range_mono ( Nat.le_succ _ ) ) );
    · rename_i k hk ih;
      have := beta_continuant_denominator_degree a U hA ( k + 1 ) ; simp_all +decide [ Finset.sum_range_succ ] ;
      have := beta_continuant_denominator_degree a U hA k; simp_all +decide [ Finset.sum_range_succ ] ; linarith;
  use M;
  intros m hm n hn i hi
  have h_telescope : ∀ k ≥ M, (betaArmAConvergent a U hA (k + 1)).coeff i = (betaArmAConvergent a U hA k).coeff i := by
    intros k hk
    apply beta_consecutive_coeff_eq a U hA k i (by
    grind);
  induction' hm with m hm ih generalizing n <;> induction' hn with n hn ih' <;> simp_all +decide [ Nat.succ_eq_add_one ];
  exact ih M le_rfl

/-- The canonical arm-A convergents are Cauchy in the Laurent valuation. -/
theorem beta_germ_limit_cauchy (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m : ℕ, ArmAU a U m) (hC : CondCU a U) :
    CauchySeq (betaArmAConvergent a U hA) := by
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
  obtain ⟨ M, hM ⟩ := beta_convergents_eventually_coeff_eq a U hA hC ( -D );
  use M;
  intro k hk l hl
  have h_val : Valued.v (betaArmAConvergent a U hA l - betaArmAConvergent a U hA k) ≤ WithZero.exp (-(-D)) := by
    rw [ LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ];
    intro n hn; specialize hM l hl k hk n hn; aesop;
  exact hγ.2 _ _ ( lt_of_le_of_lt h_val ( by simpa using hD ) )

/-
Completeness supplies the genuine arm-A germ limit.
-/
theorem beta_germ_limit (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) :
    ∃ g : ℚ⸨X⸩, Tendsto (betaArmAConvergent a U hA) atTop (𝓝 g) := by
  have := @beta_germ_limit_cauchy;
  convert this a U hA hC |> fun h => cauchySeq_tendsto_of_complete h

/-- The canonical arm-A germ. -/
noncomputable def betaArmAGerm (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) : ℚ⸨X⸩ :=
  Classical.choose (beta_germ_limit a U hA hC)

/-- The expansion attached to an arm-B witness. -/
noncomputable def betaArmBGerm (P Q : Polynomial ℚ) : ℚ⸨X⸩ :=
  polyExpansion P * (polyExpansion Q)⁻¹

/-
Arm B governance: flatness on a selected set plus the rational expansion tail.
-/
theorem beta_armB_germ_governs (a : ℕ → ℝ) (U : Remainder)
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (hflat : ∀ k : ℕ, ∃ S : Set ℕ, S ∈ U.1 ∧
      ∀ᶠ n in atTop, n ∈ S → Q.eval (n : ℚ) ≠ 0 ∧
        |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
          ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-(k : ℤ))) :
    GovAtU U (betaArmBGerm P Q) a := by
  intro N
  obtain ⟨S, hS_mem, hS_flat⟩ := hflat (Int.toNat (N + 1));
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |a n - pval (betaArmBGerm P Q) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |pval (betaArmBGerm P Q) N n - (P.eval (n : ℚ) / Q.eval (n : ℚ) : ℝ)| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
      have := @QPCF.ratSeq_governs_expansion P Q hQ N;
      obtain ⟨ C, hC ⟩ := this;
      exact ⟨ C, by filter_upwards [ hC ] with n hn hn' using by rw [ abs_sub_comm ] ; exact hn ⟩;
    use C + 1;
    filter_upwards [ hS_flat, hC, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
    intro hnS
    have h_bound : |a n - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)| ≤ (n : ℝ) ^ (-(N + 1)) := by
      exact le_trans ( hn hnS |>.2 ) ( by exact le_trans ( by norm_num ) ( zpow_le_zpow_right₀ ( mod_cast hn'' ) ( neg_le_neg ( Int.self_le_toNat _ ) ) ) );
    exact abs_le.mpr ⟨ by linarith [ abs_le.mp h_bound, abs_le.mp ( hn' hnS ) ], by linarith [ abs_le.mp h_bound, abs_le.mp ( hn' hnS ) ] ⟩;
  use C;
  have h_eventual : {n : ℕ | 1 ≤ n ∧ n ∈ S} ∈ U.1 := by
    exact Filter.inter_mem ( Filter.mem_of_superset ( U.2 ( Filter.eventually_cofinite_ne 0 ) ) fun n hn => Nat.pos_of_ne_zero hn ) hS_mem;
  obtain ⟨ M, hM ⟩ := Filter.eventually_atTop.mp hC;
  have h_eventual : {n : ℕ | 1 ≤ n ∧ n ∈ S ∧ n ≥ M} ∈ U.1 := by
    have h_eventual : {n : ℕ | n ≥ M} ∈ U.1 := by
      have h_eventual : {n : ℕ | n ≥ M} ∈ Filter.cofinite := by
        exact Set.finite_iff_bddAbove.mpr ⟨ M, fun n hn => not_lt.mp fun contra => hn contra.le ⟩;
      exact U.2 h_eventual;
    convert Filter.inter_mem ‹ { n | 1 ≤ n ∧ n ∈ S } ∈ U.1 › h_eventual using 1 ; ext ; aesop;
  exact Filter.mem_of_superset h_eventual fun n hn => ⟨ hn.1, hM n hn.2.2 hn.2.1 ⟩

/-
Below every fixed order, the arm-A limit and all sufficiently deep canonical
convergents have identical coefficients.
-/
theorem beta_germ_eventually_coeff_eq (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) (D : ℤ) :
    ∃ M, ∀ m ≥ M, ∀ i < D,
      (betaArmAGerm a U hA hC).coeff i =
        (betaArmAConvergent a U hA m).coeff i := by
  obtain ⟨ M, hM ⟩ := beta_convergents_eventually_coeff_eq a U hA hC D;
  use M;
  intro m hm i hi;
  convert tendsto_nhds_unique ( LaurentSeries.uniformContinuous_coeff i |> UniformContinuous.continuous |> Continuous.continuousAt |> fun h => h.tendsto.comp ( Classical.choose_spec ( beta_germ_limit a U hA hC ) ) ) _ using 1;
  exact tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ge_atTop M ] with n hn; rw [ Function.comp_apply, hM n hn m hm i hi ] )

/-
Real convergent error on a member of `U`, using tracking through depth `m+1`.
-/
theorem beta_real_convergent_error (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (m : ℕ) :
    ∃ S : Set ℕ, S ∈ U.1 ∧ ∀ᶠ n in atTop, n ∈ S →
      |a n -
        (((polyContNum (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) /
        (((polyContDen (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ)| ≤
      1 / ((((polyContDen (betaCanonicalPQ a U hA) (m + 1)).eval
        (n : ℚ) : ℚ) : ℝ) ^ 2) := by
  obtain ⟨ S, hS₁, hS₂ ⟩ := beta_canonical_tracking a U hA m.succ;
  refine' ⟨ S, hS₁, _ ⟩;
  have h_pos : ∀ᶠ n in atTop, n ∈ S → ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ realPQ j (a n) := by
    have h_pos : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ᶠ n in atTop, n ∈ S → 1 ≤ realPQ j (a n) := by
      intros j hj₁ hj₂;
      filter_upwards [ hS₂.2.2 j hj₂ hj₁, hS₂.1 j hj₂ ] with n hn₁ hn₂ using fun hn₃ => by rw [ hn₂ hn₃ ] ; exact_mod_cast hn₁ hn₃;
    rw [ Filter.eventually_atTop ] at *;
    choose! N hN using fun j hj₁ hj₂ => Filter.eventually_atTop.mp ( h_pos j hj₁ hj₂ );
    exact ⟨ Finset.sup ( Finset.Icc 1 ( m + 1 ) ) N, fun n hn hn' j hj₁ hj₂ => hN j hj₁ hj₂ n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Icc.mpr ⟨ hj₁, hj₂ ⟩ ) ) hn ) hn' ⟩;
  have h_cont_num_den : ∀ᶠ n in atTop, n ∈ S → contNum (fun j => realPQ j (a n)) (m + 1) = (polyContNum (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ) ∧ contDen (fun j => realPQ j (a n)) (m + 1) = (polyContDen (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ) := by
    have h_cont_num_den : ∀ᶠ n in atTop, n ∈ S → ∀ j ≤ m + 1, realPQ j (a n) = (betaCanonicalPQ a U hA j).eval (n : ℚ) := by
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
theorem beta_convergent_governs_to_degree (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (m : ℕ) (N : ℤ)
    (hN : N + 1 ≤ 2 *
      (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree) :
    ∃ S : Set ℕ, S ∈ U.1 ∧ ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S →
      |a n - pval (betaArmAConvergent a U hA m) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
  obtain ⟨ S₁, hS₁, hS₁' ⟩ := QPCF.Beta.beta_real_convergent_error a U hA m;
  have := @QPCF.ratSeq_governs_expansion;
  obtain ⟨ C₁, hC₁ ⟩ := this ( polyContNum ( betaCanonicalPQ a U hA ) ( m + 1 ) ) ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) ) ( by
    exact ne_of_apply_ne Polynomial.leadingCoeff ( by have := QPCF.Beta.beta_continuant_denominator_degree a U hA m; aesop ) ) N;
  -- By `poly_eval_abs_lower`, there exists a constant `C₂` such that for large `n`, the denominator evaluation is bounded below by `C₂ * n^degree`.
  obtain ⟨ C₂, hC₂ ⟩ := QPCF.poly_eval_abs_lower ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) ) ( by
    exact ne_of_apply_ne Polynomial.leadingCoeff ( by simpa using ne_of_gt ( beta_continuant_denominator_degree a U hA m |>.1 ) ) );
  -- By `poly_eval_abs_lower`, there exists a constant `C₃` such that for large `n`, the denominator evaluation is bounded below by `C₃ * n^degree`.
  obtain ⟨ C₃, hC₃ ⟩ : ∃ C₃ : ℝ, ∀ᶠ n : ℕ in atTop, 1 / |(polyContDen (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ)| ≤ C₃ * (n : ℝ) ^ (-(polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree : ℤ) := by
    use 1 / C₂;
    filter_upwards [ hC₂.2, Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_neg, zpow_ofNat ];
    rw [ ← mul_inv ] ; gcongr;
    exact mul_pos hC₂.1 ( pow_pos ( Nat.cast_pos.mpr hn' ) _ );
  obtain ⟨ C₄, hC₄ ⟩ : ∃ C₄ : ℝ, ∀ᶠ n : ℕ in atTop, 1 / |(polyContDen (betaCanonicalPQ a U hA) (m + 1)).eval (n : ℚ)| ^ 2 ≤ C₄ * (n : ℝ) ^ (-(N + 1) : ℤ) := by
    use C₃^2;
    filter_upwards [ hC₃, Filter.eventually_gt_atTop 0 ] with n hn hn';
    refine le_trans ?_ ( mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( mod_cast hn' ) ( show - ( N + 1 ) ≥ -2 * ( polyContDen ( betaCanonicalPQ a U hA ) ( m + 1 ) |> Polynomial.natDegree ) by linarith ) ) ( sq_nonneg _ ) );
    convert pow_le_pow_left₀ ( by positivity ) hn 2 using 1 <;> ring;
    group;
  refine' ⟨ S₁, hS₁, C₁ + C₄, _ ⟩;
  filter_upwards [ hS₁', hC₁, hC₄ ] with n hn₁ hn₂ hn₃ hn₄;
  simp_all +decide [ betaArmAConvergent ];
  exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ], by linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ] ⟩

/-
Arm A governance of the condition-(C) germ, with a fresh `U`-set per order.
-/
theorem beta_armA_germ_governs (a : ℕ → ℝ) (U : Remainder)
    (hA : ∀ m, ArmAU a U m) (hC : CondCU a U) :
    GovAtU U (betaArmAGerm a U hA hC) a := by
  intro N
  obtain ⟨m, hm⟩ := beta_continuant_denominator_degree_unbounded a U hA hC ( ( N.toNat + 1 ) * 2 );
  obtain ⟨mg, hmg⟩ := beta_germ_eventually_coeff_eq a U hA hC (N + 1);
  obtain ⟨S, hS⟩ := beta_convergent_governs_to_degree a U hA (max m mg) N (by
  have h_deg : (polyContDen (betaCanonicalPQ a U hA) (max m mg + 1)).natDegree ≥ (polyContDen (betaCanonicalPQ a U hA) (m + 1)).natDegree := by
    rw [ beta_continuant_denominator_degree a U hA _ |>.2, beta_continuant_denominator_degree a U hA _ |>.2 ];
    exact Finset.sum_le_sum_of_subset ( Finset.range_mono ( le_max_left _ _ ) );
  bv_omega);
  obtain ⟨ C, hC ⟩ := hS.2;
  obtain ⟨ M, hM ⟩ := Filter.eventually_atTop.mp hC;
  -- Since $S \in U$ and $U$ is an ultrafilter, the intersection $S \cap \{n \geq M\} \cap \{n \geq 1\}$ is also in $U$.
  have h_inter : S ∩ {n | n ≥ M} ∩ {n | 1 ≤ n} ∈ U.1 := by
    have h_inter : {n | n ≥ M} ∈ U.1 ∧ {n | 1 ≤ n} ∈ U.1 := by
      exact ⟨ U.2 <| Filter.mem_cofinite.mpr <| Set.finite_iff_bddAbove.mpr ⟨ M, fun n hn => not_lt.mp fun contra => hn <| le_of_lt contra ⟩, U.2 <| Filter.mem_cofinite.mpr <| Set.finite_iff_bddAbove.mpr ⟨ 1, fun n hn => not_lt.mp fun contra => hn <| le_of_lt contra ⟩ ⟩;
    exact Filter.inter_mem ( Filter.inter_mem hS.1 h_inter.1 ) h_inter.2;
  refine' ⟨ C, Filter.mem_of_superset h_inter _ ⟩;
  intro n hn; specialize hM n hn.1.2 hn.1.1; specialize hmg ( max m mg ) ( le_max_right m mg ) ; simp_all +decide [ pval_congr ] ;
  convert hM using 2;
  unfold pval; simp +decide [ Finset.sum_range_succ', hmg ] ;
  exact finsum_congr fun k => by aesop;

/-- An admissible germ at `U`, with arbitrary arm and witness choices.  The arm-A
clause quantifies over the full all-depth witness class rather than only the choices
used by `betaGermValue`; canonicity makes its resulting limit independent of those
finite-depth choices. -/
def BetaAdmissibleGerm (a : ℕ → ℝ) (U : Remainder) (g : ℚ⸨X⸩) : Prop :=
  (∃ (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
      (hflat : ∀ k : ℕ, ∃ S : Set ℕ, S ∈ U.1 ∧
        ∀ᶠ n in atTop, n ∈ S → Q.eval (n : ℚ) ≠ 0 ∧
          |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
            ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-(k : ℤ))),
      g = betaArmBGerm P Q) ∨
  (∃ (hA : ∀ m, ArmAU a U m) (hC : CondCU a U),
      g = betaArmAGerm a U hA hC)

/-- Every arbitrary admissible germ governs the sequence at its ultrafilter. -/
theorem beta_admissible_germ_governs (a : ℕ → ℝ) (U : Remainder) (g : ℚ⸨X⸩)
    (hg : BetaAdmissibleGerm a U g) : GovAtU U g a := by
  rcases hg with ⟨P, Q, hQ, hflat, rfl⟩ | ⟨hA, hC, rfl⟩
  · exact beta_armB_germ_governs a U P Q hQ hflat
  · exact beta_armA_germ_governs a U hA hC

/-- A selected germ value for a resolved ultrafilter. -/
noncomputable def betaGermValue (a : ℕ → ℝ) (U : Remainder)
    (h : ResolvedU a U) : ℚ⸨X⸩ := by
  classical
  exact if hB : ArmBU a U then
    betaArmBGerm (Classical.choose hB)
      (Classical.choose (Classical.choose_spec hB))
  else
    betaArmAGerm a U (Or.resolve_left h hB).1 (Or.resolve_left h hB).2

/-- The selected value is an instance of the arbitrary admissible class. -/
theorem betaGermValue_admissible (a : ℕ → ℝ) (U : Remainder)
    (h : ResolvedU a U) : BetaAdmissibleGerm a U (betaGermValue a U h) := by
  classical
  unfold betaGermValue
  split_ifs with hB
  · left
    exact ⟨Classical.choose hB,
      Classical.choose (Classical.choose_spec hB),
      (Classical.choose_spec (Classical.choose_spec hB)).1,
      (Classical.choose_spec (Classical.choose_spec hB)).2, rfl⟩
  · right
    exact ⟨(Or.resolve_left h hB).1, (Or.resolve_left h hB).2, rfl⟩

end QPCF.Beta