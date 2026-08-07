import Forward.Part2

/-!
# Finite-depth obstruction to the proposed Part 2 refactor

The proposed finite-depth theorem is false for the naive Laurent floor used by
`fFract`: a nonzero standard fractional part may have negative leading coefficient.
The real continued fraction then uses a different integer floor after evaluation.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- The Laurent series `1/2 - t`. -/
noncomputable def finiteDepthCounterexampleSeries : ℚ⸨X⸩ :=
  HahnSeries.C (1 / 2 : ℚ) - HahnSeries.single 1 1

/-- The real sequence `1/2 - 1/n`, with an irrelevant value at zero. -/
noncomputable def finiteDepthCounterexampleSeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2 : ℝ) - 1 / n

/-
The standard formal fractional part is nonzero through depth one.
-/
theorem finiteDepthCounterexample_nondeg :
    CFNondegThrough finiteDepthCounterexampleSeries 1 := by
  intro j hj; interval_cases j; simp +decide [ finiteDepthCounterexampleSeries ] ;
  unfold fFract; norm_num [ fieldLaurentGauss ] ;
  unfold GaussStructure.fract ;
  erw [ show ( 2⁻¹ : ℚ⸨X⸩ ) = HahnSeries.single 0 ( 2⁻¹ : ℚ ) by
          erw [ HahnSeries.inv_single ] ; norm_num ] ; norm_num [ fieldLaurentFloor ];
  intro h; have := congr_arg ( fun f => f.coeff 1 ) h; norm_num at this;

/-
The displayed series is the canonical expansion of `(X - 2)/(2X)`.
-/
theorem finiteDepthCounterexampleSeries_eq_ratExpansion :
    finiteDepthCounterexampleSeries =
      polyExpansion ((Polynomial.X : Polynomial ℚ) - 2) *
        (polyExpansion (2 * (Polynomial.X : Polynomial ℚ)))⁻¹ := by
  have h_poly_expansion : polyExpansion (Polynomial.X - 2) = HahnSeries.C (-2 : ℚ) + HahnSeries.single (-1) 1 := by
    unfold polyExpansion; norm_num;
    erw [ Polynomial.natDegree_X_sub_C ] ; norm_num [ Finset.sum_range_succ', Polynomial.coeff_X, Polynomial.coeff_C ] ; ring;
    exact sub_eq_neg_add ((single (-1)) 1) ((single 0) 2)
  have h_poly_expansion_inv : (polyExpansion (2 * Polynomial.X)) = HahnSeries.single (-1) 2 := by
    unfold polyExpansion; norm_num;
    norm_num [ Finset.sum_range_succ', Polynomial.coeff_X ];
  rw [ h_poly_expansion, h_poly_expansion_inv ];
  rw [ show ( single ( -1 ) 2 : ℚ⸨X⸩ ) ⁻¹ = single 1 ( 1 / 2 ) from ?_ ] ; ring;
  · ext; norm_num [ finiteDepthCounterexampleSeries ] ; ring;
    erw [ show ( 2 : ℚ⸨X⸩ ) = single 0 2 from by rfl ] ; norm_num [ HahnSeries.coeff_mul ] ; ring;
  · rw [ inv_eq_of_mul_eq_one_right ] ; norm_num [ HahnSeries.single_mul_single ]

/-
The displayed sequence is `(n - 2)/(2n)`.
-/
theorem finiteDepthCounterexampleSeq_eq_ratSeq (n : ℕ) :
    finiteDepthCounterexampleSeq n =
      (((((Polynomial.X : Polynomial ℚ) - 2).eval (n : ℚ) : ℚ) : ℝ) /
        (((2 * (Polynomial.X : Polynomial ℚ)).eval (n : ℚ) : ℚ) : ℝ)) := by
  unfold finiteDepthCounterexampleSeq; by_cases hn : n = 0 <;> simp +decide [ hn, mul_comm ] ; ring;
  rw [ mul_inv_cancel₀ ( by positivity ), one_mul ]

/-- The sequence is governed by the displayed Laurent series. -/
theorem finiteDepthCounterexample_governs :
    Governs finiteDepthCounterexampleSeries finiteDepthCounterexampleSeq := by
  rw [finiteDepthCounterexampleSeries_eq_ratExpansion]
  convert ratSeq_governs_expansion ((Polynomial.X : Polynomial ℚ) - 2)
    (2 * (Polynomial.X : Polynomial ℚ)) (by simp) using 1
  ext n
  exact finiteDepthCounterexampleSeq_eq_ratSeq n

/-
Its first real partial quotient is eventually the constant `2`.
-/
theorem finiteDepthCounterexample_realPQ_one :
    ∀ᶠ n : ℕ in atTop, realPQ 1 (finiteDepthCounterexampleSeq n) = 2 := by
  refine' Filter.eventually_atTop.mpr ⟨ 8, fun n hn => _ ⟩ ; rw [ realPQ ];
  unfold realGaussIter; norm_num [ finiteDepthCounterexampleSeq ] ;
  split_ifs <;> norm_num [ realGauss ] at *;
  · linarith;
  · erw [ show ( { O := ( Int.castRingHom ℝ ).range, floor := fun x => ( ⌊x⌋ : ℝ ), floor_mem := realGauss._proof_1, floor_eq_self := realGauss._proof_2 } : GaussStructure ℝ ).gauss ( 1 / 2 - ( n : ℝ ) ⁻¹ ) = ( 1 / 2 - ( n : ℝ ) ⁻¹ ) ⁻¹ from ?_ ];
    · norm_num [ show ⌊ ( 1 / 2 - ( n : ℝ ) ⁻¹ ) ⁻¹⌋ = 2 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ), inv_mul_cancel₀ ( by nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] : ( 1 / 2 - ( n : ℝ ) ⁻¹ ) ≠ 0 ) ], by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ), inv_mul_cancel₀ ( by nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] : ( 1 / 2 - ( n : ℝ ) ⁻¹ ) ≠ 0 ) ] ⟩ ];
    · unfold GaussStructure.gauss;
      unfold GaussStructure.fract; norm_num [ show ⌊ ( 1 / 2 - ( n : ℝ ) ⁻¹ ) ⌋ = 0 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ], by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] ⟩ ] ;

/-
Consequently no positive-degree polynomial can track that first partial quotient
on any profinite thread cylinder.
-/
theorem finiteDepthCounterexample_not_armA (t : ZHat) :
    ¬ RetiredArmA finiteDepthCounterexampleSeq t 1 := by
  rintro ⟨ M, p, hp1, hp2, hp3, hp4 ⟩;
  -- By `finiteDepthCounterexample_realPQ_one`, we know that `realPQ 1 (finiteDepthCounterexampleSeq n) = 2` for all sufficiently large `n`.
  have h_realPQ1 : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M → (p 1).eval (n : ℚ) = 2 := by
    have := hp1 1;
    filter_upwards [ this, QPCF.finiteDepthCounterexample_realPQ_one ] with n hn hn' using fun hn'' => by simpa [ ← @Rat.cast_inj ℝ ] using hn hn'' ▸ hn';
  -- Since `ThreadClass t M` is frequently hit by `ZHat.frequently_ofNat_proj t M`, there are infinitely many `n` in `ThreadClass t M`.
  have h_inf : Set.Infinite {n : ℕ | n ∈ ThreadClass t M} := by
    exact Set.infinite_of_forall_exists_gt fun n => by rcases ZHat.frequently_ofNat_proj t M with h; have := h.and_eventually ( Filter.eventually_gt_atTop n ) ; obtain ⟨ m, hm₁, hm₂ ⟩ := this.exists; exact ⟨ m, hm₁, hm₂ ⟩ ;
  -- Since `p 1` is a polynomial of degree at least 1, it can take the value 2 at most finitely many times.
  have h_finite : Set.Finite {n : ℕ | (p 1).eval (n : ℚ) = 2} := by
    have h_finite : Set.Finite {x : ℚ | (p 1).eval x = 2} := by
      refine' Set.Finite.subset ( p 1 - Polynomial.C 2 |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) _;
      simp +contextual [ Set.subset_def, sub_eq_zero ];
      exact fun x hx => ne_of_apply_ne Polynomial.natDegree <| by specialize hp4 1 ( by decide ) ; aesop;
    exact Set.Finite.subset ( h_finite.preimage fun n => by aesop ) fun n hn => hn;
  exact h_inf ( Set.Finite.subset ( h_finite.union ( Set.finite_Iic ( Classical.choose ( Filter.eventually_atTop.mp h_realPQ1 ) ) ) ) fun x hx => by by_cases hx' : x ≤ Classical.choose ( Filter.eventually_atTop.mp h_realPQ1 ) <;> [ exact Or.inr hx'; exact Or.inl <| Classical.choose_spec ( Filter.eventually_atTop.mp h_realPQ1 ) x ( le_of_not_ge hx' ) hx ] )

/-- Constant-family packaging: all hypotheses of the proposed finite-depth theorem
hold, while its `ArmA` conclusion fails. -/
theorem realPQ_quasiPoly_caseA_onClass_nondeg_is_false :
    ∃ (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (t : ZHat),
      GovC F a ∧ CFNondegThrough (F t) 1 ∧ ¬ RetiredArmA a t 1 := by
  let F : C(ZHat, ℚ⸨X⸩) :=
    ⟨fun _ => finiteDepthCounterexampleSeries, continuous_const⟩
  refine ⟨F, finiteDepthCounterexampleSeq, ZHat.ofNat 0, ?_, ?_, ?_⟩
  · intro N
    simpa [F] using finiteDepthCounterexample_governs N
  · exact finiteDepthCounterexample_nondeg
  · exact finiteDepthCounterexample_not_armA _

end QPCF