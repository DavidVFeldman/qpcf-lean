import Forward.Part3
import Forward.Part2

/-!
# Analytic layer, Part 3 slice A: thread germs and local governance

This file contains only Lemma 1.2, Definition 2.1, and Propositions 2.2–2.3.
In particular it does not state any coherence, continuity, family, converse-inclusion,
or equality result.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators LaurentSeries

/-- Canonical polynomial partial quotients attached to an all-depths arm-A thread. -/
noncomputable def part3CanonicalPQ (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (j : ℕ) : Polynomial ℚ :=
  let p := Classical.choose (Classical.choose_spec (hA j))
  p ⟨j, Nat.lt_add_one j⟩

/-
Every finite initial segment of the canonical polynomials is tracked on one
thread class.  The proof is the pinning argument of Lemma 1.1 on a common deeper
infinite arithmetic progression.
-/
theorem part3_canonical_tracking (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) :
    ∃ M : ℕ,
      (∀ j ≤ m, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
        realPQ j (a n) = (((part3CanonicalPQ a t hA j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j ≤ m, ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t M →
        ∃ z : ℤ, (part3CanonicalPQ a t hA j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j ≤ m, 1 ≤ j → ∀ᶠ n : ℕ in atTop,
        n ∈ ThreadClass t M → 1 ≤ (part3CanonicalPQ a t hA j).eval (n : ℚ)) := by
  obtain ⟨M, p, hp⟩ := hA m
  generalize_proofs at *; (
  have h_eq : ∀ j : Fin (m + 1), p j = part3CanonicalPQ a t hA j := by
    intro j
    have h_eq : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t (max M (Classical.choose (hA j))) → realPQ j (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ) ∧ realPQ j (a n) = (((part3CanonicalPQ a t hA j).eval (n : ℚ) : ℚ) : ℝ) := by
      have := Classical.choose_spec ( hA j );
      have := this.choose_spec.1 ⟨ j, Nat.lt_succ_self _ ⟩;
      filter_upwards [ this, hp.1 j ] with n hn hn' using fun hn'' => ⟨ hn' <| ThreadClass.antitone t ( le_max_left _ _ ) hn'', hn <| ThreadClass.antitone t ( le_max_right _ _ ) hn'' ⟩ ;
    have h_eq_poly : Set.Infinite {n : ℕ | n ∈ ThreadClass t (max M (Classical.choose (hA j))) ∧ (((p j).eval (n : ℚ) : ℚ) : ℝ) = (((part3CanonicalPQ a t hA j).eval (n : ℚ) : ℚ) : ℝ)} := by
      have h_eq_poly : Set.Infinite {n : ℕ | n ∈ ThreadClass t (max M (Classical.choose (hA j)))} := by
        have h_inf : ∀ M : ℕ, Set.Infinite {n : ℕ | ZHat.proj M (ZHat.ofNat n) = ZHat.proj M t} := by
          intro M
          have h_inf : Set.Infinite {n : ℕ | n ≡ (ZHat.proj M t).val [MOD M.factorial]} := by
            exact Set.infinite_of_forall_exists_gt fun n => ⟨ ( ZHat.proj M t ).val + ( n + 1 ) * M.factorial, by simp +decide [ Nat.ModEq ], by nlinarith [ Nat.factorial_pos M ] ⟩;
          refine h_inf.mono ?_ ; simp +decide [ ZMod.natCast_eq_natCast_iff' ];
          intro n hn; erw [ ← ZMod.natCast_eq_natCast_iff ] at *; aesop;
        exact h_inf _;
      rw [ Filter.eventually_atTop ] at h_eq; rcases h_eq with ⟨ N, hN ⟩ ; exact Set.Infinite.mono ( fun n hn => by specialize hN n; aesop ) ( h_eq_poly.diff ( Set.finite_Iio N ) ) ;
    have h_eq_poly : Set.Infinite {n : ℚ | (p j).eval n = (part3CanonicalPQ a t hA j).eval n} := by
      exact Set.infinite_of_forall_exists_gt fun n => by rcases h_eq_poly.exists_gt ( ⌈n⌉₊ : ℕ ) with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, mod_cast hm₁.2, Nat.lt_of_ceil_lt hm₂ ⟩ ;
    exact Classical.not_not.1 fun h => h_eq_poly <| Set.Finite.subset ( p j - part3CanonicalPQ a t hA j |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by simp_all +decide [ sub_eq_iff_eq_add ] ;
  use M;
  simp_all +decide [ Finset.mem_range, Nat.lt_succ_iff ];
  exact ⟨ fun j hj => hp.1 ⟨ j, by linarith ⟩, fun j hj n hn hn' => hp.2.1 ⟨ j, by linarith ⟩ n hn hn', fun j hj hj' => hp.2.2 ⟨ j, by linarith ⟩ hj' ⟩)

/-
Positive leading coefficients of the canonical positive-depth quotients.
Constants are allowed; eventual positivity, not positive degree, is used.
-/
theorem part3_canonical_leadingCoeff_pos (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (j : ℕ) (hj : 1 ≤ j) :
    0 < (part3CanonicalPQ a t hA j).leadingCoeff := by
  obtain ⟨ M, hM₁, hM₂, hM₃ ⟩ := QPCF.part3_canonical_tracking a t hA j;
  contrapose! hM₃;
  -- If the leading coefficient is non-positive, then for large enough $n$, the polynomial value will be negative.
  have h_neg : ∀ᶠ n : ℕ in atTop, Polynomial.eval (n : ℚ) (part3CanonicalPQ a t hA j) ≤ 0 := by
    by_cases h_deg : Polynomial.natDegree (part3CanonicalPQ a t hA j) > 0;
    · have h_neg : Filter.Tendsto (fun n : ℕ => Polynomial.eval (n : ℚ) (part3CanonicalPQ a t hA j)) Filter.atTop Filter.atBot := by
        have h_neg : Filter.Tendsto (fun x : ℚ => Polynomial.eval x (part3CanonicalPQ a t hA j)) Filter.atTop Filter.atBot := by
          rw [ Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos ];
          exact ⟨ Polynomial.natDegree_pos_iff_degree_pos.mp h_deg, hM₃ ⟩;
        exact h_neg.comp tendsto_natCast_atTop_atTop;
      exact h_neg.eventually ( Filter.eventually_le_atBot 0 );
    · rw [ Polynomial.eq_C_of_natDegree_le_zero ( le_of_not_gt h_deg ) ] at hM₃ ⊢; aesop;
  refine' ⟨ j, le_rfl, hj, _ ⟩;
  have h_inf : Set.Infinite {n : ℕ | ZHat.proj M (ZHat.ofNat n) = ZHat.proj M t} := by
    refine Set.infinite_of_forall_exists_gt ?_;
    intro n; use ( n + 1 ) * M.factorial + ( ZHat.proj M t ).val; simp +decide [ ZHat.proj ] ;
    simp +decide [ ZHat.ofNat ];
    nlinarith [ Nat.factorial_pos M ];
  rw [ Filter.frequently_atTop ];
  exact fun n => by rcases Filter.eventually_atTop.mp h_neg with ⟨ m, hm ⟩ ; rcases h_inf.exists_gt ( Max.max n m ) with ⟨ k, hk₁, hk₂ ⟩ ; exact ⟨ k, le_of_lt ( lt_of_le_of_lt ( le_max_left _ _ ) hk₂ ), hk₁, lt_of_le_of_lt ( hm k ( le_of_lt ( lt_of_le_of_lt ( le_max_right _ _ ) hk₂ ) ) ) ( by norm_num ) ⟩ ;

/-- The canonical denominator continuant has positive leading coefficient and its
exact degree is the sum of the positive-depth quotient degrees. -/
theorem part3_continuant_denominator_degree (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) :
    0 < (polyContDen (part3CanonicalPQ a t hA) (m + 1)).leadingCoeff ∧
      (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree =
        ∑ j ∈ Finset.range m, (part3CanonicalPQ a t hA (j + 1)).natDegree := by
  exact polyContDen_natDegree_of_leadingCoeff_pos _
    (part3_canonical_leadingCoeff_pos a t hA) m

/-
`CondC` genuinely supplies unbounded denominator degree.  This is the step
that permits arbitrarily long stretches of constant tracked quotients.
-/
theorem part3_continuant_denominator_degree_unbounded (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) (B : ℕ) :
    ∃ m : ℕ, B ≤ (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree := by
  obtain ⟨ m, M, p, hp ⟩ := hC ( B + ( part3CanonicalPQ a t hA 0 |> Polynomial.natDegree ) );
  obtain ⟨ M', hM' ⟩ := part3_canonical_tracking a t hA m;
  -- By polynomial pinning, each p j equals part3CanonicalPQ j.
  have hp_eq : ∀ j : Fin (m + 1), p j = part3CanonicalPQ a t hA j := by
    intro j
    have h_eq : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t (max M M') → (p j).eval (n : ℚ) = (part3CanonicalPQ a t hA j).eval (n : ℚ) := by
      filter_upwards [ hp.1 j, hM'.1 j ( Fin.is_le j ) ] with n hn hn';
      intro hn''; specialize hn ( ThreadClass.antitone t ( le_max_left _ _ ) hn'' ) ; specialize hn' ( ThreadClass.antitone t ( le_max_right _ _ ) hn'' ) ; aesop;
    apply part3_polynomial_pinning;
    any_goals exact { n : ℕ | n ∈ ThreadClass t ( max M M' ) ∧ n > ( Classical.choose ( Filter.eventually_atTop.mp h_eq ) ) };
    · have h_inf : Set.Infinite {n : ℕ | n ∈ ThreadClass t (max M M')} := by
        have h_inf : Set.Infinite {n : ℕ | n ≡ (ZHat.proj (max M M') t).val [MOD (max M M').factorial]} := by
          exact Set.infinite_of_forall_exists_gt fun n => ⟨ ( n + 1 ) * ( max M M' ).factorial + ( ZHat.proj ( max M M' ) t ).val, by simp +decide [ Nat.ModEq, Nat.add_mod, Nat.mul_mod ], by nlinarith [ Nat.factorial_pos ( max M M' ), Nat.zero_le ( ( ZHat.proj ( max M M' ) t ).val ) ] ⟩;
        refine h_inf.mono ?_;
        intro n hn; exact (by
        simp_all +decide [ ThreadClass, ZMod.natCast_eq_natCast_iff' ];
        convert hn using 1;
        erw [ ← ZMod.natCast_eq_natCast_iff ] ; aesop);
      exact Set.Infinite.diff h_inf ( Set.finite_le_nat ( Classical.choose ( Filter.eventually_atTop.mp h_eq ) ) ) |> Set.Infinite.mono fun x hx => by aesop;
    · exact fun n hn => Classical.choose_spec ( Filter.eventually_atTop.mp h_eq ) n hn.2.le hn.1;
  have := part3_continuant_denominator_degree a t hA m; simp_all +decide [ Finset.sum_range, Fin.sum_univ_succ ] ;
  exact ⟨ m, by linarith ⟩

/-
Polynomial continuants satisfy the determinant identity.
-/
theorem part3_continuant_determinant (p : ℕ → Polynomial ℚ) (m : ℕ) :
    polyContNum p (m + 1) * polyContDen p (m + 2) -
      polyContNum p (m + 2) * polyContDen p (m + 1) = (-1) ^ (m + 1) := by
  induction' m with m ih <;> simp_all +decide [ pow_succ, mul_assoc ];
  · simp +decide [ polyContNum, polyContDen ];
    ring;
  · simp_all +decide [ polyContNum, polyContDen ];
    linear_combination -ih

/-- Expansion at infinity respects polynomial addition. -/
theorem part3_polyExpansion_add (P Q : Polynomial ℚ) :
    polyExpansion (P + Q) = polyExpansion P + polyExpansion Q := by
  apply Governs.unique (polyExpansion_governs (P + Q))
  simpa only [Polynomial.eval_add, Rat.cast_add] using
    (polyExpansion_governs P).add (polyExpansion_governs Q)

/-- Expansion at infinity respects polynomial multiplication. -/
theorem part3_polyExpansion_mul (P Q : Polynomial ℚ) :
    polyExpansion (P * Q) = polyExpansion P * polyExpansion Q := by
  apply Governs.unique (polyExpansion_governs (P * Q))
  simpa only [Polynomial.eval_mul, Rat.cast_mul] using
    (polyExpansion_governs P).mul (polyExpansion_governs Q)

/-- Expansion at infinity respects polynomial negation. -/
theorem part3_polyExpansion_neg (P : Polynomial ℚ) :
    polyExpansion (-P) = -polyExpansion P := by
  apply Governs.unique (polyExpansion_governs (-P))
  simpa only [Polynomial.eval_neg, Rat.cast_neg] using
    (polyExpansion_governs P).neg

/-- The depth-`m` canonical convergent, expanded at infinity. -/
noncomputable def part3ArmAConvergent (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) : ℚ⸨X⸩ :=
  polyExpansion (polyContNum (part3CanonicalPQ a t hA) (m + 1)) *
    (polyExpansion (polyContDen (part3CanonicalPQ a t hA) (m + 1)))⁻¹

/-
The exact valuation consequence of the determinant identity: consecutive
canonical convergents agree below the sum of their denominator degrees.
-/
theorem part3_consecutive_coeff_eq
    (a : ℕ → ℝ) (t : ZHat) (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) (i : ℤ)
    (hi : i < (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree +
      (polyContDen (part3CanonicalPQ a t hA) (m + 2)).natDegree) :
    (part3ArmAConvergent a t hA (m + 1)).coeff i =
      (part3ArmAConvergent a t hA m).coeff i := by
  -- By definition of `part3ArmAConvergent`, we know that the coefficients of the Laurent series expansions of the numerators and denominators are equal.
  have h_coeff : (part3ArmAConvergent a t hA (m + 1) - part3ArmAConvergent a t hA m).coeff i = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order;
    rw [ show part3ArmAConvergent a t hA ( m + 1 ) - part3ArmAConvergent a t hA m = ( part3ArmAConvergent a t hA ( m + 1 ) - part3ArmAConvergent a t hA m ) from rfl ] ; rw [ show part3ArmAConvergent a t hA ( m + 1 ) - part3ArmAConvergent a t hA m = ( polyExpansion ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) ) * polyExpansion ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 2 ) ) ) ⁻¹ * ( - ( -1 ) ^ ( m + 1 ) ) from ?_ ] ;
    · rw [ HahnSeries.order_mul ] ; norm_num;
      · rw [ HahnSeries.order_mul ];
        · rw [ QPCF.order_laurent_inv, QPCF.order_laurent_inv ];
          · rw [ QPCF.polyExpansion_order, QPCF.polyExpansion_order ];
            · linarith;
            · exact fun h => by have := QPCF.part3_continuant_denominator_degree a t hA m; aesop;
            · have := QPCF.part3_continuant_denominator_degree a t hA ( m + 1 ) ; aesop;
          · intro h; have := QPCF.part3_continuant_denominator_degree a t hA m; simp_all +decide [ QPCF.polyExpansion_order ] ;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ QPCF.polyExpansion ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range m, ( part3CanonicalPQ a t hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ HahnSeries.coeff_single ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
          · intro h; have := QPCF.part3_continuant_denominator_degree a t hA ( m + 1 ) ; simp_all +decide ;
            rw [ polyExpansion ] at h;
            replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 2 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
            rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( part3CanonicalPQ a t hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
            · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
            · norm_cast at * ; aesop;
        · simp +zetaDelta at *;
          intro h; have := part3_continuant_denominator_degree a t hA ( m + 1 ) ; simp_all +decide ;
          unfold polyExpansion at h; simp_all +decide [ Polynomial.ext_iff ] ;
          replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( part3CanonicalPQ a t hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · exact inv_ne_zero ( polyExpansion_ne_zero _ ( by
            exact fun h => by have := QPCF.part3_continuant_denominator_degree a t hA m; aesop; ) );
      · simp +zetaDelta at *;
        constructor <;> intro h <;> have := part3_continuant_denominator_degree a t hA ( m + 1 ) <;> simp_all +decide [ polyExpansion ];
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 2 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          rw [ Finset.sum_eq_single ( ∑ j ∈ Finset.range ( m + 1 ), ( part3CanonicalPQ a t hA ( j + 1 ) |> Polynomial.natDegree ) ) ] at h <;> simp_all +decide [ Polynomial.coeff_natDegree ];
          · rw [ ← this.2, Polynomial.coeff_natDegree ] at h ; aesop;
          · norm_cast at * ; aesop;
        · replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ];
          have := part3_continuant_denominator_degree a t hA m; simp_all +decide [ polyContDen ] ;
      · norm_num;
    · unfold part3ArmAConvergent;
      field_simp;
      rw [ div_sub_div ];
      · rw [ ← neg_div, ← neg_sub ];
        congr 1;
        convert congr_arg Neg.neg ( congr_arg ( fun x : Polynomial ℚ => polyExpansion x ) ( part3_continuant_determinant ( part3CanonicalPQ a t hA ) m ) ) using 1 ; ring;
        · rw [ ← part3_polyExpansion_mul, ← part3_polyExpansion_mul, ← part3_polyExpansion_neg, ← part3_polyExpansion_add ] ; ring;
          rw [ ← part3_polyExpansion_neg ] ; ring;
        · induction m + 1 <;> simp_all +decide [ pow_succ' ];
          · unfold polyExpansion; norm_num;
          · rw [ ← part3_polyExpansion_neg ] ; ring;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 + 1 ) |> Polynomial.natDegree ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := part3_continuant_denominator_degree a t hA ( m + 1 ) ; aesop;
      · intro h; simp_all +decide [ polyExpansion ] ;
        replace h := congr_arg ( fun f => f.coeff ( - ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) |> Polynomial.natDegree : ℤ ) ) ) h ; simp_all +decide [ HahnSeries.coeff_single ] ;
        have := part3_continuant_denominator_degree a t hA m; aesop;
  simp_all +decide [ sub_eq_iff_eq_add ]

/-
Agreement of any two sufficiently deep convergents below a prescribed
coefficient threshold, obtained by telescoping consecutive agreement.
-/
theorem part3_convergents_eventually_coeff_eq
    (a : ℕ → ℝ) (t : ZHat) (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t)
    (D : ℤ) : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ i < D,
      (part3ArmAConvergent a t hA m).coeff i =
        (part3ArmAConvergent a t hA n).coeff i := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, D ≤ (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree + (polyContDen (part3CanonicalPQ a t hA) (m + 2)).natDegree := by
    obtain ⟨ M, hM ⟩ := part3_continuant_denominator_degree_unbounded a t hA hC ( Int.toNat D + 1 );
    use M;
    intro m hm; linarith [ Int.self_le_toNat D, show ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) |> Polynomial.natDegree ) ≥ ( polyContDen ( part3CanonicalPQ a t hA ) ( M + 1 ) |> Polynomial.natDegree ) from by
                                                  rw [ part3_continuant_denominator_degree a t hA m |>.2, part3_continuant_denominator_degree a t hA M |>.2 ];
                                                  exact Finset.sum_le_sum_of_subset ( Finset.range_mono hm ) ] ;
  use M;
  intros m hm n hn i hi;
  induction' hm with m hm ih generalizing n;
  · induction' hn with n hn ih generalizing i;
    · rfl;
    · rw [ ih i hi, part3_consecutive_coeff_eq a t hA n i ( by linarith [ hM n hn ] ) ];
  · grind +splitImp

/-
Lemma 1.2, Cauchy form: determinant plus the `CondC` degree-sum growth make
canonical consecutive convergents tend together to every prescribed order.
-/
theorem part3_germ_limit_cauchy (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) :
    CauchySeq (part3ArmAConvergent a t hA) := by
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
  obtain ⟨ M, hM ⟩ := part3_convergents_eventually_coeff_eq a t hA hC ( -D );
  use M;
  intro k hk l hl
  have h_val : Valued.v (part3ArmAConvergent a t hA l - part3ArmAConvergent a t hA k) ≤ WithZero.exp (-(-D)) := by
    rw [ LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ];
    intro n hn; specialize hM l hl k hk n hn; aesop;
  exact hγ.2 _ _ ( lt_of_le_of_lt h_val ( by simpa using hD ) )

/-
Lemma 1.2 (germ limit).  Completeness of `ℚ⸨X⸩` supplies the arm-A germ.
-/
theorem part3_germ_limit (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) :
    ∃ g : ℚ⸨X⸩, Tendsto (part3ArmAConvergent a t hA) atTop (𝓝 g) := by
  obtain ⟨g, hg⟩ : ∃ g : ℚ⸨X⸩, Filter.Tendsto (part3ArmAConvergent a t hA) Filter.atTop (nhds g) := by
    have h_cauchy : CauchySeq (part3ArmAConvergent a t hA) := part3_germ_limit_cauchy a t hA hC
    exact cauchy_iff_exists_le_nhds.mp h_cauchy
  use g

/-
Below any fixed order, the complete limit and all sufficiently deep
canonical convergents have identical coefficients.
-/
theorem part3_germ_eventually_coeff_eq (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) (D : ℤ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i < D,
      (Classical.choose (part3_germ_limit a t hA hC)).coeff i =
        (part3ArmAConvergent a t hA m).coeff i := by
  obtain ⟨ M, hM ⟩ := part3_convergents_eventually_coeff_eq a t hA hC D;
  use M;
  intro m hm i hi
  have h_coeff_conv : Filter.Tendsto (fun n => (part3ArmAConvergent a t hA n).coeff i) Filter.atTop (nhds ((Classical.choose (QPCF.part3_germ_limit a t hA hC)).coeff i)) := by
    convert ( LaurentSeries.uniformContinuous_coeff i ).continuous.tendsto _ |> Filter.Tendsto.comp <| Classical.choose_spec ( QPCF.part3_germ_limit a t hA hC ) using 1;
  exact tendsto_nhds_unique h_coeff_conv ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ge_atTop M ] with n hn; rw [ hM n hn m hm i hi ] ) )

/-- The canonical arm-A germ selected from Lemma 1.2. -/
noncomputable def part3ArmAGerm (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) : ℚ⸨X⸩ :=
  Classical.choose (part3_germ_limit a t hA hC)

/-- Definition 2.1: governance at a thread, with a level chosen separately for
each requested order. -/
def GovAt (t : ZHat) (g : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    n ∈ ThreadClass t M →
      |a n - pval g N n| ≤ C * (n : ℝ) ^ (-(N + 1))

/-
Proposition 2.2: an arm-B witness defines a rational germ governing `a` at
`t`.  This is the reverse triangle of the certified part-2 case-B estimate.
-/
theorem part3_armB_germ_governs (a : ℕ → ℝ) (t : ZHat)
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (hflat : ∀ k : ℕ, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      Q.eval (n : ℚ) ≠ 0 ∧
      |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤
        (n : ℝ) ^ (-(k : ℤ))) :
    GovAt t (polyExpansion P * (polyExpansion Q)⁻¹) a := by
  intro N
  by_cases hN : N < -1;
  · obtain ⟨ M, hM ⟩ := hflat 0;
    obtain ⟨ C, hC ⟩ := QPCF.ratSeq_governs_expansion P Q hQ N;
    use M, 1 + C;
    filter_upwards [ hM, hC, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'';
    intro hnM; specialize hn hnM; simp_all +decide [ abs_le ] ;
    constructor <;> nlinarith [ show ( n : ℝ ) ^ ( -1 + -N ) ≥ 1 by exact one_le_zpow₀ ( by norm_cast ) ( by linarith ) ];
  · obtain ⟨ C, hC ⟩ := QPCF.ratSeq_governs_expansion P Q hQ N;
    obtain ⟨ M, hM ⟩ := hflat ( Int.toNat ( N + 1 ) );
    refine' ⟨ M, C + 1, _ ⟩;
    filter_upwards [ hC, hM, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; intro hn'' ; simp_all +decide [ abs_le ];
    constructor <;> rw [ max_eq_left ( by linarith ) ] at * <;> norm_num [ zpow_add₀, zpow_neg, ‹0 < n›.ne' ] at * <;> linarith

/-
Pure real continued-fraction estimate used by Proposition 2.3.
-/
theorem part3_real_error_of_positive_pq (x : ℝ) (m : ℕ)
    (hpos : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ realPQ j x) :
    |x - contNum (fun j => realPQ j x) (m + 1) /
      contDen (fun j => realPQ j x) (m + 1)| ≤
      1 / (contDen (fun j => realPQ j x) (m + 1)) ^ 2 := by
  have hQ1 : 1 ≤ contDen (fun j => realPQ j x) (m + 1) := by
    exact QPCF.contDen_facts _ _ ( fun j hj₁ hj₂ => hpos j hj₁ ( by linarith ) ) |>.2
  have hQ0 : 0 ≤ contDen (fun j => realPQ j x) m := by
    apply (QPCF.contDen_facts (fun j => realPQ j x) m (fun j hj₁ hj₂ => hpos j hj₁ (by linarith))).left
  have htheta : 1 ≤ realGaussIter (m + 1) x := by
    contrapose! hpos; simp_all +decide [ realPQ ] ;
    use m + 1; simp_all +decide [ realGaussIter ] ;
    exact_mod_cast Int.floor_lt.mpr ( by norm_num; linarith )
  have hQprev : 0 ≤ contDen (fun j => realPQ j x) m := by
    exact hQ0
  have hBpos : 0 < contDen (fun j => realPQ j x) (m + 1) * (contDen (fun j => realPQ j x) (m + 1) * realGaussIter (m + 1) x + contDen (fun j => realPQ j x) m) := by
    positivity;
  have hB : |x - contNum (fun j => realPQ j x) (m + 1) / contDen (fun j => realPQ j x) (m + 1)| ≤ 1 / (contDen (fun j => realPQ j x) (m + 1) * (contDen (fun j => realPQ j x) (m + 1) * realGaussIter (m + 1) x + contDen (fun j => realPQ j x) m)) := by
    rw [ C1_real_convergent_error x m ];
    · rw [ abs_of_nonneg hBpos.le ];
    · exact fun j hj => realGaussIter_ne_zero_of_le x j ( m + 1 ) hj ( by linarith );
  exact hB.trans ( one_div_le_one_div_of_le ( by positivity ) ( by nlinarith ) )

/-
The real continued-fraction approximation estimate needed in Proposition 2.3.
It is stated separately to expose the exact fundamental-identity interface.
-/
theorem part3_real_convergent_error (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |a n -
        (((polyContNum (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) /
        (((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ)| ≤
      1 / ((((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval
        (n : ℚ) : ℚ) : ℝ) ^ 2) := by
  simp +zetaDelta at *;
  obtain ⟨ M, hM ⟩ := part3_canonical_tracking a t hA ( m + 1 );
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n ∈ ThreadClass t M → ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ (part3CanonicalPQ a t hA j).eval (n : ℚ) := by
    choose! N hN using fun j hj₁ hj₂ => Filter.eventually_atTop.mp ( hM.2.2 j hj₁ hj₂ );
    exact ⟨ Finset.sup ( Finset.Icc 1 ( m + 1 ) ) N, fun n hn hn' j hj₁ hj₂ => hN j hj₂ hj₁ n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Icc.mpr ⟨ hj₁, hj₂ ⟩ ) ) hn ) hn' ⟩;
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, ∀ n ≥ N', n ∈ ThreadClass t M → ∀ j, j ≤ m + 1 → realPQ j (a n) = (part3CanonicalPQ a t hA j).eval (n : ℚ) := by
    choose! N' hN' using fun j hj => Filter.eventually_atTop.mp ( hM.1 j hj );
    exact ⟨ Finset.sup ( Finset.Iic ( m + 1 ) ) N', fun n hn hn' j hj => hN' j hj n ( le_trans ( Finset.le_sup ( f := N' ) ( Finset.mem_Iic.mpr hj ) ) hn ) hn' ⟩;
  refine' ⟨ M, Max.max N N', fun n hn hn' => _ ⟩ ; simp_all +decide [ ThreadClass ];
  convert part3_real_error_of_positive_pq ( a n ) m _ using 1;
  · rw [ contNum_congr, contDen_congr ];
    any_goals intro j hj; exact hN' n hn.2 hn' j hj;
    rw [ contNum_eval_eq, contDen_eval_eq ];
  · congr! 2;
    · exact funext fun x => by simp +decide [ div_eq_mul_inv ] ;
    · convert contDen_eval_eq ( part3CanonicalPQ a t hA ) n ( m + 1 ) |> Eq.symm using 1;
      exact contDen_congr _ _ _ fun j hj => hN' n hn.2 hn' j ( by linarith ) ▸ rfl;
  · exact fun j hj₁ hj₂ => hN' n hn.2 hn' j hj₂ ▸ mod_cast hN n hn.1 hn' j hj₁ hj₂

/-
A fixed canonical convergent governs on its tracking class up to twice
its denominator degree.
-/
theorem part3_convergent_governs_to_degree (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (m : ℕ) (N : ℤ)
    (hN : N + 1 ≤ 2 *
      (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree) :
    ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |a n - pval (part3ArmAConvergent a t hA m) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
  revert N;
  obtain ⟨ M₁, hM₁ ⟩ := part3_real_convergent_error a t hA m;
  intro N hN
  obtain ⟨M₂, C₂, hM₂⟩ : ∃ M₂ : ℕ, ∃ C₂ : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M₂ →
    |(((polyContNum (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) /
      (((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) - pval (part3ArmAConvergent a t hA m) N n| ≤ C₂ * (n : ℝ) ^ (-(N + 1)) := by
        convert ratSeq_governs_expansion ( polyContNum ( part3CanonicalPQ a t hA ) ( m + 1 ) ) ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) ) _ N using 1;
        · constructor <;> intro h;
          · convert QPCF.ratSeq_governs_expansion ( polyContNum ( part3CanonicalPQ a t hA ) ( m + 1 ) ) ( polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) ) _ N using 1;
            exact ne_of_apply_ne Polynomial.leadingCoeff ( by exact ne_of_gt ( part3_continuant_denominator_degree ( a ) ( t ) ( hA ) m |>.1 ) );
          · obtain ⟨ C₂, hC₂ ⟩ := h;
            exact ⟨ 0, C₂, hC₂.mono fun n hn hn' => hn ⟩;
        · exact fun h => by have := part3_continuant_denominator_degree a t hA m; aesop;
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M₁ →
    c * (n : ℝ) ^ ((polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree : ℤ) ≤
    |(((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ)| := by
      have := QPCF.poly_eval_abs_lower (polyContDen (part3CanonicalPQ a t hA) (m + 1));
      by_cases h : polyContDen ( part3CanonicalPQ a t hA ) ( m + 1 ) = 0 <;> simp_all +decide;
      · have := QPCF.part3_continuant_denominator_degree a t hA m; aesop;
      · exact ⟨ this.choose, this.choose_spec.1, this.choose_spec.2.choose, fun n hn hn' => this.choose_spec.2.choose_spec n hn ⟩;
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M₁ →
    1 / (((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * ((polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree : ℤ))) := by
      use 1 / c^2;
      filter_upwards [ hc, Filter.eventually_gt_atTop 0 ] with n hn hn';
      intro hn''; specialize hn hn''; rw [ div_mul_eq_mul_div ] ; rw [ div_le_div_iff₀ ] <;> norm_cast <;> norm_num;
      · rw [ inv_mul_eq_div, le_div_iff₀ ] <;> norm_cast at * <;> norm_num at *;
        · convert pow_le_pow_left₀ ( by positivity ) hn 2 using 1 <;> ring;
          norm_num [ sq_abs ];
        · positivity;
      · contrapose! hn; aesop;
      · positivity;
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M₁ →
    1 / (((polyContDen (part3CanonicalPQ a t hA) (m + 1)).eval (n : ℚ) : ℚ) : ℝ) ^ 2 ≤ C₃ * (n : ℝ) ^ (-(N + 1)) := by
      use C₁;
      filter_upwards [ hC₁, Filter.eventually_gt_atTop 0 ] with n hn hn' using fun hn'' => le_trans ( hn hn'' ) ( mul_le_mul_of_nonneg_left ( by exact zpow_le_zpow_right₀ ( mod_cast hn'.nat_succ_le ) ( by linarith ) ) ( by
        contrapose! hn;
        exact ⟨ hn'', lt_of_lt_of_le ( mul_neg_of_neg_of_pos hn ( by positivity ) ) ( by positivity ) ⟩ ) );
  use max M₁ M₂, C₃ + C₂;
  filter_upwards [ hM₁, hM₂, hC₃ ] with n hn₁ hn₂ hn₃ hn₄;
  rw [ add_mul ];
  exact le_trans ( abs_sub_le _ _ _ ) ( add_le_add ( le_trans ( hn₁ ( ThreadClass.antitone t ( le_max_left _ _ ) hn₄ ) ) ( hn₃ ( ThreadClass.antitone t ( le_max_left _ _ ) hn₄ ) ) ) ( hn₂ ( ThreadClass.antitone t ( le_max_right _ _ ) hn₄ ) ) )

/-
Proposition 2.3: the CondC-driven arm-A germ governs on a per-order thread
class.
-/
theorem part3_armA_germ_governs (a : ℕ → ℝ) (t : ZHat)
    (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t) :
    GovAt t (part3ArmAGerm a t hA hC) a := by
  intro N;
  -- Choose m such that 2 * (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree > N + 1.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (polyContDen (part3CanonicalPQ a t hA) (m + 1)).natDegree > N + 1 := by
    have := part3_continuant_denominator_degree_unbounded a t hA hC ( Int.toNat ( N + 1 ) + 1 );
    grind;
  -- Choose mg such that for all m ≥ mg, the coefficients of the germ and the convergent are equal up to N.
  obtain ⟨mg, hmg⟩ : ∃ mg : ℕ, ∀ m ≥ mg, ∀ i < N + 1, (part3ArmAGerm a t hA hC).coeff i = (part3ArmAConvergent a t hA m).coeff i := by
    convert part3_germ_eventually_coeff_eq a t hA hC ( N + 1 ) using 1;
  obtain ⟨ M, C, h ⟩ := part3_convergent_governs_to_degree a t hA ( Max.max m mg ) N ( by
    refine' le_trans hm.le _;
    rw [ part3_continuant_denominator_degree _ _ _ _ |>.2, part3_continuant_denominator_degree _ _ _ _ |>.2 ];
    exact mul_le_mul_of_nonneg_left ( mod_cast Finset.sum_le_sum_of_subset ( Finset.range_mono ( le_max_left _ _ ) ) ) zero_le_two );
  refine' ⟨ M, C, h.mono fun n hn hn' => _ ⟩;
  convert hn hn' using 1;
  rw [ pval_congr ];
  exact fun k hk => hmg _ ( le_max_right _ _ ) _ ( by linarith )

end QPCF