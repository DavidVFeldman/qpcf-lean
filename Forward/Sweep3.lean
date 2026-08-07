import Forward.Sweep2

/-!
# Verification sweep, part 3

This file records the canonical-floor repair and the sign-sensitive reciprocal
calculation forced by the `R_N` counterexample.
-/

namespace QPCF

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter Topology HahnSeries
open scoped LaurentSeries BigOperators

/-! ## A.2: continuous canonical floor and Gauss family -/

/-
If the branch constant is nonzero, the correction is false and only the
polynomial core and residue need to be frozen.
-/
lemma bfloorFamilyValue_eq_of_nonzero_bconst
    (F : C(ZHat, ℚ⸨X⸩)) (t y : ZHat)
    (hcore : bfloorCore (F y) = bfloorCore (F t))
    (hrho : bconst (F t) (canonicalFloorPeriod (F t))
      (canonicalFloorResidue (F t) t) ≠ 0)
    (hproj : ZHat.proj (canonicalFloorPeriod (F t)) y =
      ZHat.proj (canonicalFloorPeriod (F t)) t) :
    bfloorFamilyValue F y = bfloorFamilyValue F t := by
  unfold bfloorFamilyValue boffset bcorr bconst at *;
  unfold bfloorCore at *; simp_all +decide [ canonicalFloorPeriod, canonicalFloorResidue ] ;
  unfold bfloorCore at *; simp_all +decide [ pvalQ ] ;
  have h_eq : ∀ k : ℤ, k ≤ 0 → (F y).coeff k = (F t).coeff k := by
    intro k hk; replace hcore := congr_arg ( fun f => f.coeff k ) hcore; simp_all +decide [ truncLT ] ;
    grind;
  grind

/-
At a zero branch constant, nonvanishing of the corrected fraction forces the
strictly positive tail to be nonzero.
-/
lemma bfloorTail_ne_zero_of_bconst_eq_zero
    (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat)
    (hne : fractFamilyValue F t ≠ 0)
    (hrho : bconst (F t) (canonicalFloorPeriod (F t))
      (canonicalFloorResidue (F t) t) = 0) :
    F t - HahnSeries.truncLT (1 : ℤ) (F t) ≠ 0 := by
  by_contra h_contra;
  unfold fractFamilyValue bfloorFamilyValue at hne;
  unfold boffset at hne; simp_all +decide [ bfract_eq_sub ] ;
  unfold bcorr at hne; simp_all +decide [ sub_eq_iff_eq_add ] ;

/-
Equality on a deeper cylinder descends to every lower projection.
-/
lemma zhat_proj_eq_of_proj_eq_of_le (t y : ZHat) {M K : ℕ} (hMK : M ≤ K)
    (hK : ZHat.proj K y = ZHat.proj K t) :
    ZHat.proj M y = ZHat.proj M t := by
  convert congr_arg _ hK;
  rotate_right;
  exact fun x => ZMod.castHom ( by exact Nat.factorial_dvd_factorial hMK ) _ x; all_goals exact?

/-
Order-one agreement freezes the Laurent polynomial core.
-/
lemma bfloorCore_eq_of_orderAtLeast_one {L L' : ℚ⸨X⸩}
    (h : OrderAtLeast (L' - L) 1) :
    bfloorCore L' = bfloorCore L := by
  unfold bfloorCore; ext k; by_cases hk : k < 1 <;> simp_all +decide [ sub_eq_zero ] ;
  · have h_coeff_zero : (L' - L).coeff k = 0 := by
      cases h <;> simp_all +decide [ HahnSeries.coeff_eq_zero_of_lt_order ];
      rw [ ← HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order ] ; linarith;
    simp_all +decide [ sub_eq_iff_eq_add ];
  · grind

/-
Agreement beyond the first nonzero positive-tail coefficient freezes its leading
coefficient, provided the polynomial core is already frozen.
-/
lemma bfloorTail_leadingCoeff_eq_of_orderAtLeast
    {L L' : ℚ⸨X⸩}
    (hT : L - HahnSeries.truncLT (1 : ℤ) L ≠ 0)
    (hcore : bfloorCore L' = bfloorCore L)
    (h : OrderAtLeast (L' - L)
      ((L - HahnSeries.truncLT (1 : ℤ) L).order + 1)) :
    (L' - HahnSeries.truncLT (1 : ℤ) L').leadingCoeff =
      (L - HahnSeries.truncLT (1 : ℤ) L).leadingCoeff := by
  have := @QPCF.order_eq_of_orderAtLeast_gt; have := @QPCF.order_eq_of_orderAtLeast_gt; simp_all +decide [ OrderAtLeast ] ;
  by_cases h' : L' - L = 0 <;> simp_all +decide [ sub_eq_iff_eq_add ];
  rw [ show L' - ( truncLT 1 ) L' = ( L - ( truncLT 1 ) L ) + ( L' - L ) by
        convert congr_arg ( fun x : ℚ⸨X⸩ => L' - x ) hcore using 1 ; ring!; ] ; simp_all +decide [ add_comm, add_left_comm, add_assoc ] ;
  have h_leading_coeff : (L - (truncLT 1) L + (L' - L)).coeff (order (L - (truncLT 1) L)) = (L - (truncLT 1) L).coeff (order (L - (truncLT 1) L)) := by
    grind +suggestions;
  grind +suggestions

/-
Pointwise freezing: at each thread, a finite coefficient cutoff and a finite
cylinder freeze the corrected floor.
-/
lemma bfloorFamilyValue_eventuallyEq_at
    (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat)
    (hne : fractFamilyValue F t ≠ 0) :
    bfloorFamilyValue F =ᶠ[𝓝 t] fun _ => bfloorFamilyValue F t := by
  by_cases hrho : bconst ( F t ) ( canonicalFloorPeriod ( F t ) ) ( canonicalFloorResidue ( F t ) t ) ≠ 0;
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x : ZHat, ZHat.proj M x = ZHat.proj M t → OrderAtLeast (F x - F t) 1 := by
      exact?;
    have hM' : ∀ᶠ x : ZHat in nhds t, bfloorCore (F x) = bfloorCore (F t) := by
      filter_upwards [ ZHat.cylinder_mem_nhds t M ] with x hx using bfloorCore_eq_of_orderAtLeast_one ( hM x hx );
    obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ x : ZHat, ZHat.proj D x = ZHat.proj D t → ZHat.proj (canonicalFloorPeriod (F t)) x = ZHat.proj (canonicalFloorPeriod (F t)) t := by
      exact ⟨ canonicalFloorPeriod ( F t ), fun x hx => hx ⟩;
    filter_upwards [ hM', ZHat.cylinder_mem_nhds t ( Max.max M D ) ] with x hx₁ hx₂;
    apply bfloorFamilyValue_eq_of_nonzero_bconst;
    · exact hx₁;
    · exact hrho;
    · exact hD x ( zhat_proj_eq_of_proj_eq_of_le _ _ ( le_max_right _ _ ) hx₂ );
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z : ZHat, ZHat.proj M z = ZHat.proj M t → OrderAtLeast (F z - F t) ((F t - bfloorCore (F t)).order + 1) := by
      exact?;
    have h_tail_nonzero : F t - bfloorCore (F t) ≠ 0 := by
      exact bfloorTail_ne_zero_of_bconst_eq_zero F t hne ( Classical.not_not.mp hrho );
    have h_core_eq : ∀ᶠ z in 𝓝 t, bfloorCore (F z) = bfloorCore (F t) := by
      have h_core_eq : ∀ᶠ z in 𝓝 t, OrderAtLeast (F z - F t) 1 := by
        have := continuous_cylinder_orderAtLeast F t 1;
        obtain ⟨ M, hM ⟩ := this; exact Filter.eventually_of_mem ( ZHat.cylinder_mem_nhds t M ) fun z hz => hM z hz;
      exact h_core_eq.mono fun z hz => bfloorCore_eq_of_orderAtLeast_one hz;
    have h_leadingCoeff_eq : ∀ᶠ z in 𝓝 t, (F z - bfloorCore (F z)).leadingCoeff = (F t - bfloorCore (F t)).leadingCoeff := by
      filter_upwards [ h_core_eq, Filter.eventually_of_mem ( ZHat.cylinder_mem_nhds t M ) fun z hz => hM z hz ] with z hz₁ hz₂ using bfloorTail_leadingCoeff_eq_of_orderAtLeast h_tail_nonzero hz₁ hz₂;
    have h_proj_eq : ∀ᶠ z in 𝓝 t, ZHat.proj (canonicalFloorPeriod (F t)) z = ZHat.proj (canonicalFloorPeriod (F t)) t := by
      exact ZHat.cylinder_mem_nhds t ( canonicalFloorPeriod ( F t ) );
    filter_upwards [ h_core_eq, h_leadingCoeff_eq, h_proj_eq ] with z hz₁ hz₂ hz₃ using bfloorFamilyValue_eq_of_stable F t z hz₁ hz₂ hz₃

/-
The canonical corrected floor is continuous on the pointwise-nonzero corrected
fractional locus.
-/
theorem continuous_bfloorFamilyValue (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) :
    Continuous (bfloorFamilyValue F) := by
  exact continuous_iff_continuousAt.mpr fun t => ContinuousAt.congr ( continuousAt_const ) ( bfloorFamilyValue_eventuallyEq_at F t ( hne t ) |> Filter.EventuallyEq.symm )

noncomputable def bfloorFamily (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) : C(ZHat, ℚ⸨X⸩) :=
  ⟨bfloorFamilyValue F, continuous_bfloorFamilyValue F hne⟩

noncomputable def fractFamily (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) : C(ZHat, ℚ⸨X⸩) :=
  F - bfloorFamily F hne

@[simp] theorem fractFamily_apply (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) :
    fractFamily F hne t = fractFamilyValue F t := rfl

noncomputable def gaussFamily (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) : C(ZHat, ℚ⸨X⸩) :=
  ⟨fun t => (fractFamily F hne t)⁻¹,
    (fractFamily F hne).continuous.inv₀ (fun t => by
      rw [fractFamily_apply]
      exact hne t)⟩

@[simp] theorem gaussFamily_apply (F : C(ZHat, ℚ⸨X⸩))
    (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) :
    gaussFamily F hne t = (fractFamilyValue F t)⁻¹ := rfl

/-- The sequence-level real Gauss step. -/
noncomputable def realGaussSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Int.fract (a n))⁻¹

/-- Compact cylinder glue: threadwise per-order governance by the fixed value of a
continuous Laurent family implies genuine global `GovC`. -/
lemma govC_of_local_thread_governance (G : C(ZHat, ℚ⸨X⸩)) (b : ℕ → ℝ)
    (hlocal : ∀ t : ZHat, ∀ N : ℤ, ∃ M : ℕ, ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
        |b n - pval (G t) N n| ≤ C * (n : ℝ) ^ (-(N + 1))) :
    GovC G b := by
  intro N
  choose M₀ C hC using fun t => hlocal t N
  choose Mc hMc using fun t => continuous_cylinder_orderAtLeast G t (N + 1)
  let M : ZHat → ℕ := fun t => max (M₀ t) (Mc t)
  have hM : ∀ t : ZHat, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t (M t) →
      |b n - pval (G t) N n| ≤ C t * (n : ℝ) ^ (-(N + 1)) ∧
      ∀ k : ℤ, k ≤ N → (G t).coeff k = (G (ZHat.ofNat n)).coeff k := by
    intro t
    filter_upwards [hC t] with n hn hnM
    refine ⟨hn (ThreadClass.antitone t (le_max_left _ _) hnM), ?_⟩
    intro k hk
    have ho := hMc t (ZHat.ofNat n)
      (ThreadClass.antitone t (le_max_right _ _) hnM)
    cases ho with
    | inl hz => rw [sub_eq_zero.mp hz]
    | inr ho =>
      have hz : (G (ZHat.ofNat n) - G t).coeff k = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
      rw [HahnSeries.coeff_sub] at hz
      exact (sub_eq_zero.mp hz).symm
  obtain ⟨s, hs⟩ : ∃ s : Finset ZHat,
      ⋃ t ∈ s, {z : ZHat | ZHat.proj (M t) z = ZHat.proj (M t) t} = Set.univ := by
    have hsub := (isCompact_univ : IsCompact (Set.univ : Set ZHat)).elim_nhds_subcover
      (fun t => {z : ZHat | ZHat.proj (M t) z = ZHat.proj (M t) t})
      (fun t _ => ZHat.cylinder_mem_nhds t (M t))
    exact ⟨hsub.choose,
      Set.Subset.antisymm (Set.subset_univ _) hsub.choose_spec.2⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ t ∈ s, ∀ n ≥ T,
      n ∈ ThreadClass t (M t) →
      |b n - pval (G t) N n| ≤ C t * (n : ℝ) ^ (-(N + 1)) ∧
      ∀ k : ℤ, k ≤ N → (G t).coeff k = (G (ZHat.ofNat n)).coeff k := by
    choose! T hT using fun t => Filter.eventually_atTop.mp (hM t)
    exact ⟨Finset.sup s T, fun t ht n hn hn' =>
      hT t n (le_trans (Finset.le_sup ht) hn) hn'⟩
  refine ⟨∑ t ∈ s, |C t|, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop T] with n hn
  obtain ⟨t, ht⟩ := Set.mem_iUnion₂.mp
    (hs.symm ▸ Set.mem_univ (ZHat.ofNat n))
  have h := hT t ht.1 n hn ht.2
  rw [pval_congr (fun k hk => h.2 k hk)] at h
  exact le_trans h.1 (mul_le_mul_of_nonneg_right
    (le_trans (le_abs_self _) (Finset.single_le_sum
      (fun t _ => abs_nonneg (C t)) ht.1)) (by positivity))

/-- The corrected fractional value is exactly the established branch fractional
series for its canonical period and thread residue. -/
lemma fractFamilyValue_eq_bfract (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) :
    fractFamilyValue F t = bfract (F t) (canonicalFloorPeriod (F t))
      (canonicalFloorResidue (F t) t) := by
  rw [bfract_eq_sub]
  rfl

/-
The corrected branch floor has no positive-exponent coefficients, so every
nonnegative truncation evaluates it exactly at depth zero.
-/
lemma pval_bfloorFamilyValue_eq_zero (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat)
    (K : ℤ) (hK : 0 ≤ K) (n : ℕ) :
    pval (bfloorFamilyValue F t) K n = pval (bfloorFamilyValue F t) 0 n := by
  unfold bfloorFamilyValue boffset;
  unfold pval;
  rw [ finsum_congr ];
  intro x; by_cases hx : x ≤ 0 <;> by_cases hx' : x ≤ K <;> simp +decide [ hx, hx' ] ;
  · bv_omega;
  · split_ifs <;> norm_cast;
    · linarith;
    · linarith;
    · simp_all +decide [ bcorr, bconst ];
      exact Or.inl hx.ne';
    · erw [ HahnSeries.coeff_single ] ; aesop

/-- Positivity of the corrected branch fraction only needs its nonvanishing;
irrationality in the older interface was used solely to establish that fact. -/
lemma bfract_leadingCoeff_pos_of_ne {L : ℚ⸨X⸩} {D r : ℕ}
    (hne : bfract L D r ≠ 0) : 0 < (bfract L D r).leadingCoeff := by
  by_cases hcase : bconst L D r + (if bcorr L D r then 1 else 0) ≠ 0
  · have horder : (bfract L D r).order = 0 := by
      apply le_antisymm
      · apply HahnSeries.order_le_of_coeff_ne_zero
        rw [bfract_coeff_zero]
        exact hcase
      · exact bfract_order_nonneg L D r
    have hlead : (bfract L D r).leadingCoeff = (bfract L D r).coeff 0 := by
      rw [HahnSeries.leadingCoeff_eq, horder]
    rw [hlead, bfract_coeff_zero]
    exact lt_of_le_of_ne
      (add_nonneg (Int.fract_nonneg _) (by split_ifs <;> norm_num)) hcase.symm
  · have heq : bfract L D r = L - HahnSeries.truncLT (1 : ℤ) L := by
      simp_all +decide [bfract, boffset]
    have hlead : 0 ≤ (L - HahnSeries.truncLT (1 : ℤ) L).leadingCoeff := by
      contrapose! hcase
      simp_all +decide [bcorr]
      split_ifs <;> simp_all +decide [bconst]
    exact heq ▸ lt_of_le_of_ne hlead (Ne.symm (by simpa [heq] using hne))

/-- The complementary corrected branch fraction is likewise positive and nonzero. -/
lemma oneSub_bfract_pos_of_ne {L : ℚ⸨X⸩} {D r : ℕ}
    (hne : bfract L D r ≠ 0) :
    (1 : ℚ⸨X⸩) - bfract L D r ≠ 0 ∧
      0 < ((1 : ℚ⸨X⸩) - bfract L D r).leadingCoeff := by
  have hpos : 0 < ((1 : ℚ⸨X⸩) - bfract L D r).leadingCoeff := by
    by_cases hc : bcorr L D r
    · have heq : 1 - bfract L D r = -(L - HahnSeries.truncLT (1 : ℤ) L) := by
        unfold bfract
        rw [if_pos hc, hc.1]
        norm_num
      rw [heq, HahnSeries.leadingCoeff_neg]
      linarith [hc.2]
    · have hcoeff : 0 < ((1 : ℚ⸨X⸩) - bfract L D r).coeff 0 := by
        simp_all +decide [bfract, bconst]
        erw [HahnSeries.coeff_single]
        norm_num
        exact Int.fract_lt_one _
      have horder : ((1 : ℚ⸨X⸩) - bfract L D r).order = 0 := by
        apply le_antisymm
        · contrapose! hcoeff
          rw [HahnSeries.coeff_eq_zero_of_lt_order]
          aesop
        · exact oneSub_bfract_order_nonneg L D r
      rw [HahnSeries.leadingCoeff_eq, horder]
      exact hcoeff
  exact ⟨fun h => by rw [h] at hpos; simp at hpos, hpos⟩

/-- Quantitative two-sided nondegeneracy for a nonzero corrected branch fraction. -/
lemma bfract_pval_nondeg_of_ne {L : ℚ⸨X⸩} {D r : ℕ}
    (hne : bfract L D r ≠ 0) (K : ℤ)
    (hK1 : (bfract L D r).order ≤ K)
    (hK2 : ((1 : ℚ⸨X⸩) - bfract L D r).order ≤ K) :
    ∃ c : ℝ, ∃ M : ℕ, 0 < c ∧
      (M : ℤ) ≤ max (bfract L D r).order ((1 - bfract L D r).order) ∧
      ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M ≤ pval (bfract L D r) K n ∧
          pval (bfract L D r) K n ≤ 1 - c / (n : ℝ) ^ M := by
  obtain ⟨o1, ho1⟩ : ∃ o1 : ℕ, (bfract L D r).order = o1 := by
    exact ⟨Int.toNat (order (bfract L D r)), by
      rw [Int.toNat_of_nonneg (bfract_order_nonneg L D r)]⟩
  obtain ⟨o2, ho2⟩ : ∃ o2 : ℕ, ((1 : ℚ⸨X⸩) - bfract L D r).order = o2 := by
    exact ⟨Int.toNat (order (1 - bfract L D r)), by
      rw [Int.toNat_of_nonneg (oneSub_bfract_order_nonneg L D r)]⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ, 0 < L1 ∧
      Filter.Tendsto (fun n : ℕ => pval (bfract L D r) K n * (n : ℝ) ^ o1)
        Filter.atTop (nhds L1) := by
    have h := pval_mul_pow_tendsto (bfract L D r) o1 K ho1 (ho1 ▸ hK1)
    refine ⟨_, ?_, h⟩
    have hp := bfract_leadingCoeff_pos_of_ne hne
    simpa [HahnSeries.leadingCoeff_eq, ho1] using hp
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ, 0 < L2 ∧
      Filter.Tendsto (fun n : ℕ => pval (1 - bfract L D r) K n * (n : ℝ) ^ o2)
        Filter.atTop (nhds L2) := by
    have h := pval_mul_pow_tendsto (1 - bfract L D r) o2 K ho2 (ho2 ▸ hK2)
    refine ⟨_, ?_, h⟩
    have hp := (oneSub_bfract_pos_of_ne hne).2
    simpa [HahnSeries.leadingCoeff_eq, ho2] using hp
  have h_pval_sub : ∀ n : ℕ, 1 ≤ n →
      pval (1 - bfract L D r) K n = 1 - pval (bfract L D r) K n := by
    intro n hn
    have hs : pval (1 - bfract L D r) K n =
        pval 1 K n - pval (bfract L D r) K n := by
      convert pval_add 1 (-bfract L D r) K n using 1
      · ring
      · rw [pval_neg]
        ring
    rw [hs, pval_one]
    · linarith [bfract_order_nonneg L D r]
    · linarith
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c / (n : ℝ) ^ (max o1 o2) ≤ L1 / 2 / (n : ℝ) ^ o1 ∧
      c / (n : ℝ) ^ (max o1 o2) ≤ L2 / 2 / (n : ℝ) ^ o2 := by
    refine ⟨min (L1 / 2) (L2 / 2), ?_, ?_⟩
    · norm_num [hL1.1, hL2.1]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      constructor <;> gcongr <;> norm_num [hn] <;> linarith
  refine ⟨c, max o1 o2, hc_pos, ?_, ?_⟩
  · rw [ho1, ho2]
    norm_cast
  filter_upwards [hc,
    hL1.2.eventually (lt_mem_nhds <| half_lt_self hL1.1),
    hL2.2.eventually (lt_mem_nhds <| half_lt_self hL2.1),
    Filter.eventually_ge_atTop 1] with n hn hn1 hn2 hn3
  simp_all +decide [div_le_iff₀, pow_pos]
  constructor <;> nlinarith
    [show (n : ℝ) ^ o1 > 0 by positivity,
     show (n : ℝ) ^ o2 > 0 by positivity,
     mul_div_cancel₀ (L1 / 2) (by positivity : (n : ℝ) ^ o1 ≠ 0),
     mul_div_cancel₀ (L2 / 2) (by positivity : (n : ℝ) ^ o2 ≠ 0)]

/-
The canonical period selected from the polynomial core is also a floor period
of the original Laurent series, since depth-zero evaluation only sees exponents at
most zero.
-/
theorem canonicalFloorPeriod_isFloorPeriod (L : ℚ⸨X⸩) :
    IsFloorPeriod L (canonicalFloorPeriod L) := by
  obtain ⟨ D, hD ⟩ := chosenPeriod_spec ( bfloorCore L );
  refine' ⟨ D, fun m n hm hn hmn => _ ⟩;
  convert hD m n hm hn hmn using 1;
  · unfold pvalQ;
    unfold bfloorCore; simp +decide [ HahnSeries.coeff_truncLT ] ;
    grind;
  · unfold pvalQ; simp +decide [ bfloorCore ] ;
    grind +extAll

/-- The depth-zero value of the canonical floor family is the real cast of the
corresponding branch floor value. -/
theorem pval_bfloorFamilyValue_eq_bfloorVal
    (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) (n : ℕ) :
    pval (bfloorFamilyValue F t) 0 n =
      ((bfloorVal (F t) (canonicalFloorPeriod (F t))
        (canonicalFloorResidue (F t) t) n : ℚ) : ℝ) := by
  let L := F t
  let D := canonicalFloorPeriod L
  let r := canonicalFloorResidue L t
  have h_const : ∀ c : ℚ, pval (HahnSeries.C c) 0 n = c := by
    intro c
    convert pval_eq_finset_sum (HahnSeries.C c) 0 n using 1
    rw [Finset.sum_eq_single 0] <;> norm_num
    · erw [HahnSeries.coeff_single]
      norm_num
    · intro b hb₁ hb₂ hb₃
      erw [HahnSeries.coeff_single]
      aesop
    · intro h
      exact HahnSeries.coeff_eq_zero_of_lt_order h
  have h_trunc : pval (truncLT (1 : ℤ) L) 0 n = pval L 0 n := by
    unfold pval
    simp +decide [Finset.sum_ite]
    rw [← finsum_congr fun k => ?_]
    by_cases hk : k ≤ 0 <;> by_cases hk' : k < 1 <;>
      simp +decide [hk, hk'] <;> omega
  change pval (boffset L D r) 0 n = ((bfloorVal L D r n : ℚ) : ℝ)
  simp only [boffset, bfloorVal]
  convert congr_arg₂ (· + ·) h_trunc
      (congr_arg Neg.neg (h_const (bconst L D r + if bcorr L D r then 1 else 0))) using 1
  · convert pval_add (truncLT 1 L)
        (-HahnSeries.C (bconst L D r + if bcorr L D r then 1 else 0)) 0 n using 1
    · rw [sub_eq_add_neg]
    · rw [pval_neg]
  · rw [← pvalQ_cast]
    push_cast
    ring

/-
A fixed multiple of a strictly faster-decaying integral power is eventually
bounded by half of a positive slower-decaying power.
-/
lemma eventually_zpow_le_half_pow (C c : ℝ) (hc : 0 < c) (M : ℕ) (E : ℤ)
    (hME : (M : ℤ) < E) :
    ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-E) ≤ (c / 2) / (n : ℝ) ^ M := by
  have h_lim : Filter.Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-E : ℤ) * n ^ M) Filter.atTop (nhds 0) := by
    have h_lim : Filter.Tendsto (fun n : ℕ => C * (n : ℝ) ^ ((-E : ℤ) + M)) Filter.atTop (nhds 0) := by
      convert tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero _ |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2 ; norm_num;
      all_goals first | infer_instance | linarith;
    refine h_lim.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ mul_assoc, ← zpow_natCast, ← zpow_add₀ ( by positivity ) ] );
  filter_upwards [ h_lim.eventually ( gt_mem_nhds <| show 0 < c / 2 by positivity ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by rw [ le_div_iff₀ <| by positivity ] ; linarith;

/-
A sufficiently deep thread cylinder fixes the canonical residue.
-/
lemma canonicalFloorResidue_eq_mod_on_thread (L : ℚ⸨X⸩) (t : ZHat) :
    ∃ M : ℕ, ∀ n ∈ ThreadClass t M,
      n ≡ canonicalFloorResidue L t [MOD canonicalFloorPeriod L] := by
  use canonicalFloorPeriod L;
  unfold ThreadClass canonicalFloorResidue; simp +decide [ Nat.ModEq ] ;
  intro n hn; have := congr_arg ( fun x : ZMod ( Nat.factorial ( canonicalFloorPeriod L ) ) => x.val ) hn; norm_num at this;
  convert congr_arg ( · % canonicalFloorPeriod L ) this using 1;
  unfold ZHat.ofNat; simp +decide [ ZMod.val_natCast ] ;
  rw [ Nat.mod_mod_of_dvd _ ( Nat.dvd_factorial ( Nat.pos_of_ne_zero ( by
    exact Nat.pos_iff_ne_zero.mp ( canonicalFloorPeriod_isFloorPeriod L |>.1 ) ) ) ( Nat.le_refl _ ) ) ]

/-
On a suitable cylinder, global governance may be evaluated against the fixed
Laurent value at the cylinder center.
-/
lemma govC_fixed_on_thread (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (t : ZHat) (K : ℤ) :
    ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      n ∈ ThreadClass t M →
        |a n - pval (F t) K n| ≤ C * (n : ℝ) ^ (-(K + 1)) := by
  obtain ⟨ C, hC ⟩ := hgov K;
  obtain ⟨ M, hM ⟩ := continuous_cylinder_orderAtLeast F t ( K + 1 );
  refine' ⟨ M, C, hC.mono fun n hn hn' => _ ⟩;
  have h_coeff_eq : ∀ k : ℤ, k ≤ K → (F (ZHat.ofNat n)).coeff k = (F t).coeff k := by
    intro k hk; specialize hM ( ZHat.ofNat n ) hn'; cases hM ;
    · grind;
    · have h_coeff_eq : (F (ZHat.ofNat n) - F t).coeff k = 0 := by
        exact HahnSeries.coeff_eq_zero_of_lt_order ( by linarith );
      exact eq_of_sub_eq_zero h_coeff_eq;
  convert hn using 2 ; unfold pval ; simp +decide [ h_coeff_eq ] ;
  exact finsum_congr fun k => finsum_congr fun hk => by rw [ h_coeff_eq k hk ] ;

/-
The fixed thread value splits exactly into its canonical floor and corrected
fractional parts at every nonnegative truncation order.
-/
lemma pval_canonicalFloor_add_bfract (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat)
    (K : ℤ) (hK : 0 ≤ K) (n : ℕ) :
    pval (F t) K n = pval (bfloorFamilyValue F t) 0 n +
      pval (bfract (F t) (canonicalFloorPeriod (F t))
        (canonicalFloorResidue (F t) t)) K n := by
  convert pval_add ( bfloorFamilyValue F t ) ( bfract ( F t ) ( canonicalFloorPeriod ( F t ) ) ( canonicalFloorResidue ( F t ) t ) ) K n using 1;
  · unfold bfloorFamilyValue bfract; simp +decide [ boffset ] ;
  · rw [ pval_bfloorFamilyValue_eq_zero F t K hK n ]

/-- Eventually the actual floor is exactly the corrected depth-zero floor model
on a sufficiently deep cylinder through the fixed thread. -/
lemma floor_pinning {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      (⌊a n⌋ : ℝ) = pval (bfloorFamilyValue F t) 0 n := by
  classical
  let D := canonicalFloorPeriod (F t)
  let r := canonicalFloorResidue (F t) t
  let B := bfract (F t) D r
  have hBne : B ≠ 0 := by
    have hb := fractFamilyValue_eq_bfract F t
    have ht := hne t
    rw [hb] at ht
    simpa [B, D, r] using ht
  let K := max B.order ((1 - B).order) + 1
  have hK1 : B.order ≤ K := by dsimp [K]; omega
  have hK2 : (1 - B).order ≤ K := by dsimp [K]; omega
  obtain ⟨c, m, hc, hm, hpinch⟩ :=
    bfract_pval_nondeg_of_ne hBne K hK1 hK2
  obtain ⟨Mc, C, herror⟩ := govC_fixed_on_thread F a hgov t K
  obtain ⟨Md, hres⟩ := canonicalFloorResidue_eq_mod_on_thread (F t) t
  have hB0 : (0 : ℤ) ≤ B.order := by
    change (0 : ℤ) ≤ (bfract (F t) D r).order
    exact bfract_order_nonneg (F t) D r
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact le_add_of_le_of_nonneg (le_trans hB0 (le_max_left _ _)) (by norm_num)
  have hm' : (m : ℤ) ≤ max B.order ((1 - B).order) := by
    change (m : ℤ) ≤ max
      (bfract (F t) D r).order ((1 - bfract (F t) D r).order)
    exact hm
  have hmK : (m : ℤ) < K + 1 := by
    dsimp [K]
    omega
  have hbeat := eventually_zpow_le_half_pow C c hc m (K + 1) hmK
  refine ⟨max Mc Md, ?_⟩
  filter_upwards [herror, hpinch, hbeat, Filter.eventually_ge_atTop 1]
    with n hnerr hnpinch hnbeat hn1 hnmem
  have hnMc : n ∈ ThreadClass t Mc :=
    ThreadClass.antitone t (le_max_left _ _) hnmem
  have hnMd : n ∈ ThreadClass t Md :=
    ThreadClass.antitone t (le_max_right _ _) hnmem
  have herr : |a n - pval (F t) K n| ≤ (c / 2) / (n : ℝ) ^ m :=
    le_trans (hnerr hnMc) hnbeat
  have hsplit := pval_canonicalFloor_add_bfract F t K hK0 n
  change pval (F t) K n = pval (bfloorFamilyValue F t) 0 n + pval B K n at hsplit
  obtain ⟨z, hzq⟩ := bfloorVal_intVal
    (canonicalFloorPeriod_isFloorPeriod (F t)) r hn1 (hres n hnMd)
  have hz : pval (bfloorFamilyValue F t) 0 n = (z : ℝ) := by
    rw [pval_bfloorFamilyValue_eq_bfloorVal]
    exact_mod_cast hzq
  have hwindow : (0 : ℝ) < a n - z ∧ a n - z < 1 := by
    have hp := hnpinch
    change c / (n : ℝ) ^ m ≤ pval B K n ∧
      pval B K n ≤ 1 - c / (n : ℝ) ^ m at hp
    have habs := abs_le.mp herr
    rw [hsplit, hz] at habs
    have hpow : 0 < (n : ℝ) ^ m := by positivity
    have hcpow : 0 < c / (n : ℝ) ^ m := div_pos hc hpow
    have hhalf : (c / 2) / (n : ℝ) ^ m = (c / (n : ℝ) ^ m) / 2 := by ring
    rw [hhalf] at habs
    constructor <;> linarith
  have hfloor : ⌊a n⌋ = z := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith [hwindow.1, hwindow.2]
  rw [hfloor, hz]

/-
Lowering a finite Poincaré truncation only introduces a finite tail, whose
terms all decay at least as fast as the first omitted exponent.
-/
lemma pval_truncation_tail_bound (L : ℚ⸨X⸩) (N K : ℤ) (hNK : N ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |pval L K n - pval L N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
  refine' ⟨ ∑ k ∈ Finset.Icc ( N + 1 ) K, |L.coeff k|, _, _ ⟩;
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _;
  · refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ; rw [ pval_eq_finset_sum L K n, pval_eq_finset_sum L N n ] ; simp +decide [ Finset.sum_ite ] ; ring;
    rw [ ← Finset.sum_sdiff ( Finset.Icc_subset_Icc_right hNK ) ] ; norm_num [ add_comm, zpow_add₀, zpow_sub₀, show n ≠ 0 by linarith ] ; ring_nf;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( show Finset.Icc ( order L ) K \ Finset.Icc ( order L ) N ⊆ Finset.Icc ( 1 + N ) K from _ ) fun _ _ _ => abs_nonneg _ ) _;
    · grind;
    · rw [ Finset.sum_mul _ _ _ ] ; rw [ Finset.sum_mul _ _ _ ] ; refine' Finset.sum_le_sum fun i hi => _ ; ring_nf ; norm_num [ hn, show n ≠ 0 by linarith ] ;
      rw [ mul_assoc, ← mul_inv ] ; gcongr;
      rw [ ← zpow_one_add₀ ( by positivity ) ] ; exact zpow_le_zpow_right₀ ( by norm_cast ) ( by linarith [ Finset.mem_Icc.mp hi ] ) ;

/-
The pinned corrected floor governs the actual integer-part sequence locally.
-/
lemma floor_local_governance {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) (N : ℤ) :
    ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |(⌊a n⌋ : ℝ) - pval (bfloorFamily F hne t) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
  obtain ⟨M₁, hM₁⟩ := floor_pinning (F := F) (a := a) (hgov := hgov) (hne := hne) (t := t);
  by_cases hN : 0 ≤ N;
  · refine' ⟨ M₁, 0, _ ⟩ ; simp_all +decide [ bfloorFamily ];
    obtain ⟨ M₂, hM₂ ⟩ := hM₁; use M₂; intros n hn hn'; rw [ hM₂ n hn hn', sub_eq_zero ] ; rw [ pval_bfloorFamilyValue_eq_zero F t N hN n ] ;
  · obtain ⟨C, hC⟩ := pval_truncation_tail_bound (bfloorFamilyValue F t) N 0 (by linarith);
    exact ⟨ M₁, C, by filter_upwards [ hM₁, hC.2 ] with n hn₁ hn₂ hn₃ using by simpa [ hn₁ hn₃ ] using hn₂ ⟩

/-
After floor pinning, subtracting the pinned floor from fixed-value governance
identifies the actual fractional part with the corrected fractional series.
-/
lemma fract_local_approx {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0)
    (t : ZHat) (K : ℕ) :
    ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |Int.fract (a n) - pval (fractFamilyValue F t) K n| ≤
        C * (n : ℝ) ^ (-((K : ℤ) + 1)) := by
  revert t;
  intro t
  obtain ⟨M₁, hM₁⟩ := floor_pinning (F := F) (a := a) (hgov := hgov) (hne := hne) (t := t);
  obtain ⟨M₂, hM₂⟩ := govC_fixed_on_thread F a hgov t K;
  obtain ⟨C, hC⟩ := hM₂;
  use max M₁ M₂, C;
  filter_upwards [hM₁, hC] with n hn₁ hn₂ hn₃;
  have h_fract : Int.fract (a n) = a n - pval (bfloorFamilyValue F t) 0 n := by
    rw [ Int.fract, hn₁ ( ThreadClass.antitone t ( le_max_left _ _ ) hn₃ ) ];
  convert hn₂ ( ThreadClass.antitone t ( le_max_right _ _ ) hn₃ ) using 1 ; rw [ h_fract ] ; rw [ pval_canonicalFloor_add_bfract F t K ( by linarith ) n ] ; ring;
  rw [ fractFamilyValue_eq_bfract ]

/-- The reciprocal of the pinned corrected fraction governs the real Gauss step locally. -/
lemma gauss_local_governance {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) (N : ℤ) :
    ∃ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |realGaussSeq a n - pval (gaussFamily F hne t) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
  classical
  -- ### abbreviations and order data
  set L : ℚ⸨X⸩ := F t with hLdef
  set D : ℕ := canonicalFloorPeriod L with hDdef
  set r : ℕ := canonicalFloorResidue L t with hrdef
  have hHb : fractFamilyValue F t = bfract L D r := fractFamilyValue_eq_bfract F t
  have hneB : bfract L D r ≠ 0 := by rw [← hHb]; exact hne t
  have ho1 : (0 : ℤ) ≤ (bfract L D r).order := bfract_order_nonneg L D r
  have ho2 : (0 : ℤ) ≤ ((1 : ℚ⸨X⸩) - bfract L D r).order :=
    oneSub_bfract_order_nonneg L D r
  set s₀ : ℕ := (bfract L D r).order.toNat with hs₀def
  set s₁ : ℕ := (((1 : ℚ⸨X⸩) - bfract L D r).order).toNat with hs₁def
  set smax : ℕ := max s₀ s₁ with hsmaxdef
  have hord : (bfract L D r).order = (s₀ : ℤ) := (Int.toNat_of_nonneg ho1).symm
  have hord1 : ((1 : ℚ⸨X⸩) - bfract L D r).order = (s₁ : ℤ) :=
    (Int.toNat_of_nonneg ho2).symm
  -- ### the budget
  set K : ℕ := N.toNat + 2 * smax + 2 with hKdef
  have hs₀K : s₀ ≤ K := by
    rw [hKdef, hsmaxdef]
    omega
  have hK1 : (bfract L D r).order ≤ (K : ℤ) := by
    rw [hord]
    exact_mod_cast (show s₀ ≤ K by rw [hKdef, hsmaxdef]; omega)
  have hK2 : ((1 : ℚ⸨X⸩) - bfract L D r).order ≤ (K : ℤ) := by
    rw [hord1]
    exact_mod_cast (show s₁ ≤ K by rw [hKdef, hsmaxdef]; omega)
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
  have hNK : N ≤ (K : ℤ) := by
    have := Int.self_le_toNat N
    have h2 : (N.toNat : ℤ) ≤ (K : ℤ) := by exact_mod_cast by omega
    omega
  -- ### the pinch at K, with the K-independent exponent bound
  obtain ⟨c, M', hc, hM'le, hpinch⟩ :=
    bfract_pval_nondeg_of_ne hneB (K : ℤ) hK1 hK2
  have hM'smax : M' ≤ smax := by
    rw [hord, hord1] at hM'le
    have : ((M' : ℤ)) ≤ max (s₀ : ℤ) (s₁ : ℤ) := hM'le
    have h2 : max (s₀ : ℤ) (s₁ : ℤ) = ((smax : ℤ)) := by
      simp [hsmaxdef, Nat.cast_max]
    omega
  -- ### fixed-value governance at K on a cylinder
  obtain ⟨Mc, C₀, herror⟩ := govC_fixed_on_thread F a hgov t (K : ℤ)
  set C : ℝ := max C₀ 1 with hCdef
  have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
  have herror' : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t Mc →
      |a n - pval L (K : ℤ) n| ≤ C * (n : ℝ) ^ (-((K : ℤ) + 1)) := by
    filter_upwards [herror, eventually_ge_atTop 1] with n hn hn1 hmem
    exact le_trans (hn hmem)
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zpow_nonneg (by positivity) _))
  -- ### floor pinning
  obtain ⟨Mf, hMf⟩ := floor_pinning hgov hne t
  -- ### inverse approximation at K
  have hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M' ≤ pval (bfract L D r) (K : ℤ) n :=
    hpinch.mono fun n hn => hn.1
  obtain ⟨Ci, hCi0, hCi⟩ :=
    pval_inv_approx_gen (bfract L D r) hneB K s₀ M' c hc hs₀K
      (by omega) hord hlow
  -- ### truncation tail from K down to N
  obtain ⟨Ct, hCt0, hCt⟩ :=
    pval_truncation_tail_bound ((bfract L D r)⁻¹) N (K : ℤ) hNK
  -- ### the level and the constant
  refine ⟨max Mc Mf, 2 * C / c ^ 2 + Ci + Ct, ?_⟩
  filter_upwards [herror', hpinch, hCi, hCt, hMf,
    eventually_ge_atTop (max 1 ⌈2 * C / c⌉₊)]
    with n herrn hpin hCin hCtn hMfn hnlarge hmem
  have hmemC : n ∈ ThreadClass t Mc :=
    ThreadClass.antitone t (le_max_left _ _) hmem
  have hmemF : n ∈ ThreadClass t Mf :=
    ThreadClass.antitone t (le_max_right _ _) hmem
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnlarge
  have hnthreshold : ⌈2 * C / c⌉₊ ≤ n := le_trans (le_max_right _ _) hnlarge
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnbeat : 2 * C / c ≤ (n : ℝ) := by
    exact le_trans (Nat.le_ceil (2 * C / c)) (by exact_mod_cast hnthreshold)
  -- base facts for exponent monotonicity: (n:ℝ)^e ≤ (n:ℝ)^e' for e ≤ e'
  have hmono : ∀ e e' : ℤ, e ≤ e' → (n : ℝ) ^ e ≤ (n : ℝ) ^ e' :=
    fun e e' h => zpow_le_zpow_right₀ hnR h
  -- ### the fract identity and the fract error
  have hfloor : (⌊a n⌋ : ℝ) = pval (bfloorFamilyValue F t) 0 n := hMfn hmemF
  have hfract_def : Int.fract (a n) = a n - (⌊a n⌋ : ℝ) := by
    rw [Int.fract]
  have hsplit := pval_canonicalFloor_add_bfract F t (K : ℤ) hK0 n
  have hfr_err :
      |Int.fract (a n) - pval (bfract L D r) (K : ℤ) n| ≤
        C * (n : ℝ) ^ (-((K : ℤ) + 1)) := by
    have : Int.fract (a n) - pval (bfract L D r) (K : ℤ) n
        = a n - pval L (K : ℤ) n := by
      rw [hfract_def, hfloor, hsplit]; ring
    rw [this]; exact herrn hmemC
  -- ### positivity of the fract (error beats the pinch by ≥ one power)
  have hpvpos : c / (n : ℝ) ^ M' ≤ pval (bfract L D r) (K : ℤ) n := hpin.1
  have hcpos : (0 : ℝ) < c / (n : ℝ) ^ M' := by positivity
  have hbeat : C * (n : ℝ) ^ (-((K : ℤ) + 1)) ≤ (c / 2) / (n : ℝ) ^ M' := by
    -- 2C ≤ c·n^{K+1−M'} once n ≥ 2C/c, and K+1−M' ≥ 1; absorb into the
    -- eventuality by strengthening the `eventually_ge_atTop` bound:
    -- replace the `1` above by `max 1 ⌈2*C/c⌉₊` and use n ≥ 2C/c here.
    have hn2 : (2 * C / c) ≤ (n : ℝ) ^ ((K : ℤ) + 1 - M') := by
      calc (2 * C / c) ≤ (n : ℝ) ^ (1 : ℤ) := by simpa using hnbeat
        _ ≤ (n : ℝ) ^ ((K : ℤ) + 1 - M') := hmono _ _ (by
              have : (M' : ℤ) ≤ (K : ℤ) := by
                exact_mod_cast le_trans hM'smax (by omega)
              omega)
    have hMle : (M' : ℤ) ≤ (K : ℤ) + 1 := by
      exact_mod_cast le_trans hM'smax (by rw [hKdef]; omega)
    have hsplitpow : (n : ℝ) ^ ((K : ℤ) + 1) =
        (n : ℝ) ^ (M' : ℤ) * (n : ℝ) ^ ((K : ℤ) + 1 - M') := by
      rw [← zpow_add₀ (by positivity : (n : ℝ) ≠ 0)]
      congr 1
      omega
    have hbase : 2 * C ≤ c * (n : ℝ) ^ ((K : ℤ) + 1 - M') := by
      calc
        2 * C = c * (2 * C / c) := by field_simp
        _ ≤ c * (n : ℝ) ^ ((K : ℤ) + 1 - M') :=
          mul_le_mul_of_nonneg_left hn2 hc.le
    have hscaled := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ (n : ℝ) ^ (M' : ℤ) by positivity)
    rw [zpow_neg, hsplitpow]
    field_simp
    convert hscaled using 1 <;> simp only [zpow_natCast] <;> ring
  have hfrpos : (c / 2) / (n : ℝ) ^ M' ≤ Int.fract (a n) := by
    have h1 : pval (bfract L D r) (K : ℤ) n - C * (n : ℝ) ^ (-((K : ℤ) + 1))
        ≤ Int.fract (a n) := by
      have := abs_le.mp hfr_err; linarith [this.1]
    have : (c / 2) / (n : ℝ) ^ M'
        ≤ pval (bfract L D r) (K : ℤ) n - C * (n : ℝ) ^ (-((K : ℤ) + 1)) := by
      have hhalf : c / (n : ℝ) ^ M' - (c / 2) / (n : ℝ) ^ M'
          = (c / 2) / (n : ℝ) ^ M' := by ring
      linarith [hpvpos, hbeat]
    linarith
  have hfrne : Int.fract (a n) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hfrpos)
  have hpvne : pval (bfract L D r) (K : ℤ) n ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hcpos hpvpos)
  -- ### T1: elementary reciprocal bound
  have hT1 : |(Int.fract (a n))⁻¹ - (pval (bfract L D r) (K : ℤ) n)⁻¹|
      ≤ (2 * C / c ^ 2) * (n : ℝ) ^ (-(N + 1)) := by
    rw [inv_sub_inv hfrne hpvne, abs_div]
    have hnum : |pval (bfract L D r) (K : ℤ) n - Int.fract (a n)|
        ≤ C * (n : ℝ) ^ (-((K : ℤ) + 1)) := by
      rw [abs_sub_comm]; exact hfr_err
    have hden : (c / 2) / (n : ℝ) ^ M' * (c / (n : ℝ) ^ M')
        ≤ |Int.fract (a n) * pval (bfract L D r) (K : ℤ) n| := by
      rw [abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hfrpos)
        (lt_of_lt_of_le hcpos hpvpos))]
      exact mul_le_mul hfrpos hpvpos (le_of_lt hcpos)
        (le_trans (by positivity) hfrpos)
    have hstep : |pval (bfract L D r) (K : ℤ) n - Int.fract (a n)| /
        |Int.fract (a n) * pval (bfract L D r) (K : ℤ) n|
        ≤ (C * (n : ℝ) ^ (-((K : ℤ) + 1))) /
          ((c / 2) / (n : ℝ) ^ M' * (c / (n : ℝ) ^ M')) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    refine le_trans hstep ?_
    -- simplify: RHS = (2C/c²)·n^{2M' − (K+1)} ≤ (2C/c²)·n^{-(N+1)}
    have hexp : (2 * (M' : ℤ)) + (-((K : ℤ) + 1)) ≤ -(N + 1) := by
      have h1 : ((M' : ℤ)) ≤ ((smax : ℤ)) := by exact_mod_cast hM'smax
      have h2 : (N : ℤ) ≤ (N.toNat : ℤ) := Int.self_le_toNat N
      have h3 : ((K : ℤ)) = (N.toNat : ℤ) + 2 * (smax : ℤ) + 2 := by
        exact_mod_cast hKdef
      omega
    calc (C * (n : ℝ) ^ (-((K : ℤ) + 1))) /
          ((c / 2) / (n : ℝ) ^ M' * (c / (n : ℝ) ^ M'))
        = (2 * C / c ^ 2) * ((n : ℝ) ^ (M' : ℤ) * (n : ℝ) ^ (M' : ℤ)
            * (n : ℝ) ^ (-((K : ℤ) + 1))) := by
          field_simp
          simp only [zpow_natCast]
      _ = (2 * C / c ^ 2) * (n : ℝ) ^ ((2 * (M' : ℤ)) + (-((K : ℤ) + 1))) := by
          rw [← zpow_add₀ (by positivity : (n:ℝ) ≠ 0),
              ← zpow_add₀ (by positivity : (n:ℝ) ≠ 0)]
          ring_nf
      _ ≤ (2 * C / c ^ 2) * (n : ℝ) ^ (-(N + 1)) := by
          exact mul_le_mul_of_nonneg_left (hmono _ _ hexp) (by positivity)
  -- ### T2: formal inverse at K, exponent cleared to N+1
  have hT2 : |pval ((bfract L D r)⁻¹) (K : ℤ) n
      - (pval (bfract L D r) (K : ℤ) n)⁻¹| ≤ Ci * (n : ℝ) ^ (-(N + 1)) := by
    refine le_trans hCin ?_
    have hE : (N + 1 : ℤ) ≤ ((K - s₀ + 1 - M' : ℕ) : ℤ) := by
      have h1 : s₀ + M' ≤ 2 * smax := by
        have := Nat.le_max_left s₀ s₁; have := Nat.le_max_right s₀ s₁; omega
      have h2 : K - s₀ + 1 - M' = K + 1 - s₀ - M' := by omega
      have h3 : N.toNat + 3 ≤ K + 1 - s₀ - M' := by omega
      have h4 : (N : ℤ) ≤ (N.toNat : ℤ) := Int.self_le_toNat N
      push_cast [h2]; omega
    calc Ci / (n : ℝ) ^ (K - s₀ + 1 - M')
        = Ci * (n : ℝ) ^ (-((K - s₀ + 1 - M' : ℕ) : ℤ)) := by
          rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      _ ≤ Ci * (n : ℝ) ^ (-(N + 1)) :=
          mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) hCi0
  -- ### T3: truncation tail
  have hT3 : |pval ((bfract L D r)⁻¹) (K : ℤ) n
      - pval ((bfract L D r)⁻¹) N n| ≤ Ct * (n : ℝ) ^ (-(N + 1)) := hCtn
  -- ### assemble
  have hgoal : realGaussSeq a n - pval (gaussFamily F hne t) N n
      = ((Int.fract (a n))⁻¹ - (pval (bfract L D r) (K : ℤ) n)⁻¹)
      + ((pval (bfract L D r) (K : ℤ) n)⁻¹ - pval ((bfract L D r)⁻¹) (K : ℤ) n)
      + (pval ((bfract L D r)⁻¹) (K : ℤ) n - pval ((bfract L D r)⁻¹) N n) := by
    have hg : pval (gaussFamily F hne t) N n = pval ((bfract L D r)⁻¹) N n := by
      rw [gaussFamily_apply, hHb]
    rw [realGaussSeq, hg]; ring
  calc |realGaussSeq a n - pval (gaussFamily F hne t) N n|
      ≤ |(Int.fract (a n))⁻¹ - (pval (bfract L D r) (K : ℤ) n)⁻¹|
        + |pval ((bfract L D r)⁻¹) (K : ℤ) n
            - (pval (bfract L D r) (K : ℤ) n)⁻¹|
        + |pval ((bfract L D r)⁻¹) (K : ℤ) n - pval ((bfract L D r)⁻¹) N n| := by
        rw [hgoal]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
        rw [abs_sub_comm]
    _ ≤ (2 * C / c ^ 2) * (n : ℝ) ^ (-(N + 1)) + Ci * (n : ℝ) ^ (-(N + 1))
        + Ct * (n : ℝ) ^ (-(N + 1)) := add_le_add (add_le_add hT1 hT2) hT3
    _ = (2 * C / c ^ 2 + Ci + Ct) * (n : ℝ) ^ (-(N + 1)) := by ring


/-- Local analytic core of A.2(ii): on a sufficiently deep cylinder through a
fixed thread, both corrected depth-zero operations are governed to any prescribed
order by the corresponding fixed Laurent values. -/
lemma proposition_A_2_ii_local {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) (t : ZHat) (N : ℤ) :
    ∃ M : ℕ, ∃ Cg Cf : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t M →
      |realGaussSeq a n - pval (gaussFamily F hne t) N n| ≤
        Cg * (n : ℝ) ^ (-(N + 1)) ∧
      |(⌊a n⌋ : ℝ) - pval (bfloorFamily F hne t) N n| ≤
        Cf * (n : ℝ) ^ (-(N + 1)) := by
  obtain ⟨Mg, Cg, hg⟩ := gauss_local_governance hgov hne t N
  obtain ⟨Mf, Cf, hf⟩ := floor_local_governance hgov hne t N
  refine ⟨max Mg Mf, Cg, Cf, ?_⟩
  filter_upwards [hg, hf] with n hgn hfn hmem
  exact ⟨hgn (ThreadClass.antitone t (le_max_left _ _) hmem),
    hfn (ThreadClass.antitone t (le_max_right _ _) hmem)⟩

/-- A.2(ii): corrected depth-zero tracking and inversion give genuine governance of
both the real Gauss step and the integer-part sequence. -/
theorem proposition_A_2_ii {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) :
    GovC (gaussFamily F hne) (realGaussSeq a) ∧
      GovC (bfloorFamily F hne) (fun n => (⌊a n⌋ : ℝ)) := by
  constructor
  · apply govC_of_local_thread_governance
    intro t N
    obtain ⟨M, Cg, Cf, h⟩ := proposition_A_2_ii_local hgov hne t N
    exact ⟨M, Cg, h.mono fun n hn hnM => (hn hnM).1⟩
  · apply govC_of_local_thread_governance
    intro t N
    obtain ⟨M, Cg, Cf, h⟩ := proposition_A_2_ii_local hgov hne t N
    exact ⟨M, Cf, h.mono fun n hn hnM => (hn hnM).2⟩

/-- A.2(iii): uniqueness of governing families identifies the transported Gauss and
integer-part families with the corrected pointwise constructions. -/
theorem proposition_A_2_iii {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovC F a) (hne : ∀ t, fractFamilyValue F t ≠ 0) :
    govGenFamily ⟨realGaussSeq a, ⟨gaussFamily F hne,
      (proposition_A_2_ii hgov hne).1⟩⟩ = gaussFamily F hne ∧
    govGenFamily ⟨(fun n => (⌊a n⌋ : ℝ)), ⟨bfloorFamily F hne,
      (proposition_A_2_ii hgov hne).2⟩⟩ = bfloorFamily F hne := by
  constructor <;> apply govGenFamily_eq_iff.mpr
  · exact (proposition_A_2_ii hgov hne).1
  · exact (proposition_A_2_ii hgov hne).2

/-! ## Rational-constant finite stretches -/

/-- Qualitative rational-constant exhaustion already implicit in the certified branch
divergence theorem: an irrational branch reaches negative order. -/
theorem rational_constant_stretch_exhaustion
    {L : ℚ⸨X⸩} (hL : ¬ IsRat L) (β : BranchDatum L) :
    ∃ m : ℕ, (β.tower m).order < 0 := by
  simpa only [Set.infinite_coe_iff] using (β.btower_order_infinitely_neg hL).nonempty

/-! ## The sign-corrected reciprocal boundary calculation -/

/-- Exact six-term model with free fifth and sixth coefficients. -/
noncomputable def rnSixTermModel (c5 c6 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    1 / (2 * (n : ℝ)^2) - 1 / (2 * (n : ℝ)^3) +
      1 / (4 * (n : ℝ)^4) + c5 / (n : ℝ)^5 + c6 / (n : ℝ)^6

/-- Error after removing the exact integral boundary `2n²+2n+1`. -/
noncomputable def rnReciprocalError (c5 c6 : ℝ) (n : ℕ) : ℝ :=
  (rnSixTermModel c5 c6 n)⁻¹ - (2 * (n : ℝ)^2 + 2 * n + 1)

/-
Exact normalized reciprocal-error formula, away from the finitely many possible
zeros of its denominator.
-/
lemma rnReciprocalError_exact_formula (c5 c6 : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * rnReciprocalError c5 c6 n =
        (-4 * c5 - (1 / 2 + 4 * c5 + 4 * c6) / (n : ℝ) -
            (2 * c5 + 4 * c6) / (n : ℝ)^2 - 2 * c6 / (n : ℝ)^3) /
          (1 - 1 / (n : ℝ) + 1 / (2 * (n : ℝ)^2) +
            2 * c5 / (n : ℝ)^3 + 2 * c6 / (n : ℝ)^4) := by
  unfold rnReciprocalError;
  refine' Filter.eventually_atTop.mpr ⟨ 100 + ⌈|c5| * 4 + |c6| * 4⌉₊, fun n hn => _ ⟩;
  rw [ inv_eq_one_div, div_sub', mul_div_assoc' ];
  · rw [ div_eq_div_iff ];
    · unfold rnSixTermModel; ring;
      grind;
    · unfold rnSixTermModel;
      split_ifs <;> norm_num at *;
      · linarith;
      · field_simp;
        cases abs_cases c5 <;> cases abs_cases c6 <;> nlinarith [ Nat.le_ceil ( |c5| * 4 + |c6| * 4 ), show ( n : ℝ ) ≥ 100 + ⌈|c5| * 4 + |c6| * 4⌉₊ by exact_mod_cast hn, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 2, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 3, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 4, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 5, pow_pos ( show ( n : ℝ ) > 0 by positivity ) 6 ];
    · rcases n with ( _ | _ | n ) <;> norm_num at *;
      · linarith [ Nat.le_ceil ( |c5| * 4 + |c6| * 4 ) ];
      · field_simp;
        cases abs_cases c5 <;> cases abs_cases c6 <;> nlinarith [ Nat.le_ceil ( |c5| * 4 + |c6| * 4 ), ( by norm_cast : ( 100 : ℝ ) + ⌈|c5| * 4 + |c6| * 4⌉₊ ≤ n + 1 + 1 ), pow_nonneg ( by positivity : 0 ≤ ( n : ℝ ) ) 2, pow_nonneg ( by positivity : 0 ≤ ( n : ℝ ) ) 3 ];
  · unfold rnSixTermModel;
    split_ifs <;> norm_num;
    · linarith;
    · field_simp;
      cases abs_cases c5 <;> cases abs_cases c6 <;> nlinarith [ Nat.le_ceil ( |c5| * 4 + |c6| * 4 ), show ( n : ℝ ) ≥ 100 + ⌈|c5| * 4 + |c6| * 4⌉₊ by exact_mod_cast hn, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 2, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 3, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 4, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 5 ]

/-
The coefficient of `n⁻¹` in the reciprocal error is `-4c₅`.
-/
theorem rnReciprocalError_first_coefficient (c5 c6 : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * rnReciprocalError c5 c6 n)
      atTop (𝓝 (-4 * c5)) := by
  -- Apply the hypothesis `this` to rewrite the limit expression.
  have h_rewrite : Filter.Tendsto (fun n : ℕ => (-4 * c5 - (1 / 2 + 4 * c5 + 4 * c6) / (n : ℝ) - (2 * c5 + 4 * c6) / (n : ℝ)^2 - 2 * c6 / (n : ℝ)^3) / (1 - 1 / (n : ℝ) + 1 / (2 * (n : ℝ)^2) + 2 * c5 / (n : ℝ)^3 + 2 * c6 / (n : ℝ)^4)) Filter.atTop (nhds (-4 * c5)) := by
    exact le_trans ( Filter.Tendsto.div ( Filter.Tendsto.sub ( Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( Filter.Tendsto.add ( Filter.Tendsto.add ( Filter.Tendsto.add ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using Filter.Tendsto.const_mul_atTop zero_lt_two ( tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( by positivity ) ) ( by norm_num );
  refine' h_rewrite.congr' ( by filter_upwards [ QPCF.rnReciprocalError_exact_formula c5 c6 ] with n hn; rw [ hn ] )

/-
If `c₅=0`, the next normalized coefficient is `-(1/2+4c₆)`.
-/
theorem rnReciprocalError_second_coefficient (c6 : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * rnReciprocalError 0 c6 n)
      atTop (𝓝 (-(1 / 2 + 4 * c6))) := by
  have h_rewrite : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) * rnReciprocalError 0 c6 n)) Filter.atTop (nhds (-(1 / 2 + 4 * c6))) := by
    have := QPCF.rnReciprocalError_exact_formula 0 c6;
    rw [ Filter.tendsto_congr' ( by filter_upwards [ this ] with n hn; rw [ hn ] ) ];
    -- Simplify the expression inside the limit.
    suffices h_simplify : Filter.Tendsto (fun n : ℕ => (- (1 / 2 + 4 * c6) - 4 * c6 / (n : ℝ) - 2 * c6 / (n : ℝ)^2) / (1 - 1 / (n : ℝ) + 1 / (2 * (n : ℝ)^2) + 2 * c6 / (n : ℝ)^4)) Filter.atTop (nhds (-(1 / 2 + 4 * c6))) by
      refine h_simplify.congr' ?_;
      filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn;
      field_simp;
      ring;
    exact le_trans ( Filter.Tendsto.div ( Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( Filter.Tendsto.add ( Filter.Tendsto.add ( tendsto_const_nhds.sub ( tendsto_one_div_atTop_nhds_zero_nat ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using Filter.Tendsto.const_mul_atTop zero_lt_two ( tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ) ( tendsto_const_nhds.div_atTop ( by simpa only [ ← Nat.cast_pow ] using tendsto_natCast_atTop_atTop.comp ( by norm_num ) ) ) ) ( by norm_num ) ) ( by norm_num );
  simpa only [ sq, mul_assoc ] using h_rewrite

/-- Thus the certified value `c₆=-1/12` gives the negative coefficient `-1/6`. -/
theorem rnReciprocalError_RN_sign :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * rnReciprocalError 0 (-1 / 12) n)
      atTop (𝓝 (-1 / 6)) := by
  convert rnReciprocalError_second_coefficient (-1 / 12) using 1 <;> norm_num

/- Consequently positive `c₅` puts the reciprocal eventually below its integral
boundary. -/
theorem rnReciprocalError_eventually_neg_of_c5_pos {c5 c6 : ℝ} (hc5 : 0 < c5) :
    ∀ᶠ n : ℕ in atTop, rnReciprocalError c5 c6 n < 0 := by
  have h_tendsto_neg : Filter.Tendsto (fun n : ℕ => (n : ℝ) * rnReciprocalError c5 c6 n) Filter.atTop (nhds (-4 * c5)) := by
    convert rnReciprocalError_first_coefficient c5 c6 using 1;
  filter_upwards [ h_tendsto_neg.eventually ( gt_mem_nhds <| show -4 * c5 < 0 by linarith ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by nlinarith [ show ( n : ℝ ) > 0 by exact Nat.cast_pos.mpr hn' ] ;

end QPCF

#print axioms QPCF.continuous_bfloorFamilyValue
#print axioms QPCF.proposition_A_2_ii
#print axioms QPCF.proposition_A_2_iii
#print axioms QPCF.rational_constant_stretch_exhaustion
#print axioms QPCF.rnReciprocalError_first_coefficient
#print axioms QPCF.rnReciprocalError_eventually_neg_of_c5_pos