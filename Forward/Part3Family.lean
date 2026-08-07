import Forward.Part3Germs

/-!
# Analytic layer, Part 3 slice B: coherent germs and the continuous family

This file contains only Proposition 3.2 and Theorem 3.3.  It does not state global
`GovC`, a converse inclusion, a set equality, or a transported isomorphism.
-/

namespace QPCF

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology
open scoped BigOperators LaurentSeries

/-- The Laurent expansion selected by an arm-B witness. -/
noncomputable def part3ArmBGerm (a : ℕ → ℝ) (t : ZHat) (hB : ArmB a t) : ℚ⸨X⸩ :=
  polyExpansion (Classical.choose hB) *
    (polyExpansion (Classical.choose (Classical.choose_spec hB)))⁻¹

/-- An admissible germ value at a thread: the expansion attached to an arbitrary
arm-B witness, or the CondC-driven limit attached to arbitrary arm-A data. -/
def Part3AdmissibleGerm (a : ℕ → ℝ) (t : ZHat) (g : ℚ⸨X⸩) : Prop :=
  (∃ (P Q : Polynomial ℚ) (_hQ : Q ≠ 0)
      (_hflat : ∀ k : ℕ, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
        n ∈ ThreadClass t M → Q.eval (n : ℚ) ≠ 0 ∧
          |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
            ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-(k : ℤ))),
      g = polyExpansion P * (polyExpansion Q)⁻¹) ∨
  (∃ (hA : ∀ m : ℕ, ArmA' a t m) (hC : CondC a t),
      g = part3ArmAGerm a t hA hC)

/-- The genuinely selected germ family.  On an arm-B thread it uses a chosen
rational witness; otherwise `CorrectedDef32TR'` supplies arm A and CondC and it uses
the limit furnished by `part3_germ_limit`. -/
noncomputable def F_a (a : ℕ → ℝ) (ha : CorrectedDef32TR' a) (t : ZHat) : ℚ⸨X⸩ := by
  classical
  exact if hB : ArmB a t then part3ArmBGerm a t hB
    else part3ArmAGerm a t (Or.resolve_left (ha t) hB).1
      (Or.resolve_left (ha t) hB).2

/-
The selected value is itself admissible.
-/
theorem F_a_admissible (a : ℕ → ℝ) (ha : CorrectedDef32TR' a) (t : ZHat) :
    Part3AdmissibleGerm a t (F_a a ha t) := by
  unfold F_a;
  split_ifs;
  · exact Or.inl ⟨ _, _, Classical.choose_spec ‹ArmB a t› |> Classical.choose_spec |> And.left, Classical.choose_spec ‹ArmB a t› |> Classical.choose_spec |> And.right, rfl ⟩;
  · exact Or.inr ⟨ _, _, rfl ⟩

/-
Every admissible germ has the per-order governance proved in Propositions 2.2
and 2.3, independently of all witness choices.
-/
theorem part3_admissible_germ_governs (a : ℕ → ℝ) (t : ZHat) (g : ℚ⸨X⸩)
    (hg : Part3AdmissibleGerm a t g) : GovAt t g a := by
  rcases hg with ( ⟨ P, Q, hQ, hflat, rfl ⟩ | ⟨ hA, hC, rfl ⟩ );
  · exact part3_armB_germ_governs a t P Q hQ hflat
  · exact QPCF.part3_armA_germ_governs a t hA hC

/-
Finite-order uniqueness on a frequent class.  If two germs approximate the same
sequence through order `K` on that class, all their coefficients through `K` agree.
-/
theorem part3_coeff_eq_of_common_governance (a : ℕ → ℝ) (f g : ℚ⸨X⸩)
    (S : Set ℕ) (hS : ∃ᶠ n in atTop, n ∈ S) (K : ℤ)
    (hf : ∃ C : ℝ, ∀ᶠ n in atTop,
      n ∈ S → |a n - pval f K n| ≤ C * (n : ℝ) ^ (-(K + 1)))
    (hg : ∃ C : ℝ, ∀ᶠ n in atTop,
      n ∈ S → |a n - pval g K n| ≤ C * (n : ℝ) ^ (-(K + 1))) :
    ∀ k : ℤ, k ≤ K → f.coeff k = g.coeff k := by
  intro k hk
  by_contra h_neq_k
  have h_coeff_neq_k : ¬(f.coeff k = g.coeff k) := by
    assumption
  -- By assumption, $pval (f - g) K n = O(n^{-(K+1)})$ on $S$.
  have h_pval_diff : ∃ C, ∀ᶠ n in atTop, n ∈ S → |(pval (f - g) K n)| ≤ C * (n : ℝ) ^ (-(K + 1)) := by
    have h_pval_diff : ∀ᶠ n in atTop, n ∈ S → |pval (f - g) K n| ≤ |a n - pval f K n| + |a n - pval g K n| := by
      have h_pval_diff : ∀ n : ℕ, pval (f - g) K n = pval f K n - pval g K n := by
        intro n; exact (by
          have := QPCF.pval_add f (-g) K n; simp_all +decide [ sub_eq_add_neg ] ;
          exact QPCF.pval_neg g K n ▸ rfl;
        )
      generalize_proofs at *; (
      filter_upwards [ ] using fun n hn => by rw [ h_pval_diff n ] ; cases abs_cases ( a n - pval f K n ) <;> cases abs_cases ( a n - pval g K n ) <;> cases abs_cases ( pval f K n - pval g K n ) <;> linarith;)
    generalize_proofs at *; (
    obtain ⟨ C₁, hC₁ ⟩ := hf; obtain ⟨ C₂, hC₂ ⟩ := hg; use C₁ + C₂; filter_upwards [ h_pval_diff, hC₁, hC₂ ] with n hn₁ hn₂ hn₃; intro hn₄; exact le_trans ( hn₁ hn₄ ) ( by rw [ add_mul ] ; exact add_le_add ( hn₂ hn₄ ) ( hn₃ hn₄ ) ) ;)
  generalize_proofs at *; (
  -- Let $m$ be the smallest integer such that $m \leq K$ and $(f - g).coeff m \neq 0$.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m ≤ K ∧ (f - g).coeff m ≠ 0 ∧ ∀ n : ℤ, n < m → n ≤ K → (f - g).coeff n = 0 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m ≤ K ∧ (f - g).coeff m ≠ 0 := by
      exact ⟨ k, hk, sub_ne_zero_of_ne h_neq_k ⟩
    generalize_proofs at *; (
    have h_min : ∃ m ∈ {n : ℤ | n ≤ K ∧ (f - g).coeff n ≠ 0}, ∀ n ∈ {n : ℤ | n ≤ K ∧ (f - g).coeff n ≠ 0}, m ≤ n := by
      apply_rules [ Int.exists_least_of_bdd ];
      · exact ⟨ ( f - g ).order, fun n hn => by exact HahnSeries.order_le_of_coeff_ne_zero hn.2 ⟩;
      · exact ⟨ m, hm ⟩
    generalize_proofs at *; (
    exact ⟨ h_min.choose, h_min.choose_spec.1.1, h_min.choose_spec.1.2, fun n hn₁ hn₂ => Classical.not_not.1 fun hn₃ => not_lt_of_ge ( h_min.choose_spec.2 n ⟨ hn₂, hn₃ ⟩ ) hn₁ ⟩))
  generalize_proofs at *; (
  -- Then $pval (f - g) K n = (f - g).coeff m * n^{-m} + O(n^{-(m+1)})$.
  have h_pval_diff_expansion : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, n ∈ S → |pval (f - g) K n - (f - g).coeff m * (n : ℝ) ^ (-m)| ≤ C * (n : ℝ) ^ (-(m + 1)) := by
    have h_pval_diff_expansion : ∀ᶠ n : ℕ in atTop, n ∈ S → |pval (f - g) K n - (f - g).coeff m * (n : ℝ) ^ (-m)| ≤ ∑ j ∈ Finset.Icc (m + 1) K, |(f - g).coeff j| * (n : ℝ) ^ (-j) := by
      filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn hnS
      generalize_proofs at *; (
      have h_pval_diff_expansion : pval (f - g) K n = ∑ j ∈ Finset.Icc m K, (f - g).coeff j * (n : ℝ) ^ (-j) := by
        unfold pval; simp +decide [ Finset.sum_ite, hm ] ;
        rw [ ← finsum_mem_coe_finset ] ; congr ; ext ; simp +decide [ hm.2.2 ] ;
        by_cases h : m ≤ ‹ℤ› <;> simp_all +decide [ sub_eq_iff_eq_add ]
      generalize_proofs at *; (
      rw [ h_pval_diff_expansion, Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; norm_num [ abs_mul, abs_of_nonneg, hn.le ];
      exact le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun x hx => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ ( n ^ x : ℝ ) ⁻¹ ) ] ) |> le_trans <| by rw [ show ( Finset.Icc ( m + 1 ) K : Finset ℤ ) = Finset.Ioc m K by ext; aesop ] ;))
    generalize_proofs at *; (
    refine' ⟨ ∑ j ∈ Finset.Icc ( m + 1 ) K, |( f - g ).coeff j|, _ ⟩
    generalize_proofs at *; (
    filter_upwards [ h_pval_diff_expansion, Filter.eventually_gt_atTop 0 ] with n hn hn' ; intro hn'' ; refine le_trans ( hn hn'' ) ?_ ; rw [ Finset.sum_mul _ _ _ ] ; gcongr ; aesop;
    · exact_mod_cast hn';
    · linarith [ Finset.mem_Icc.mp ‹_› ]))
  generalize_proofs at *; (
  -- Since $m \leq K$, we have $n^{-m} \geq n^{-(K+1)}$ for large $n$.
  obtain ⟨C, hC⟩ := h_pval_diff
  obtain ⟨C', hC'⟩ := h_pval_diff_expansion
  have h_bound : ∀ᶠ n : ℕ in atTop, n ∈ S → |(f - g).coeff m * (n : ℝ) ^ (-m)| ≤ (C + C') * (n : ℝ) ^ (-(m + 1)) := by
    filter_upwards [ hC, hC', Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; intro hnS ; simp_all +decide [ abs_le ] ; (
    -- Since $m \leq K$, we have $n^{-m} \geq n^{-(K+1)}$ for large $n$, thus $C * n^{-1 + -K} \leq C * n^{-1 + -m}$.
    have h_bound : C * (n : ℝ) ^ (-1 + -K) ≤ C * (n : ℝ) ^ (-1 + -m) := by
      exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( mod_cast hn'' ) ( by linarith ) ) ( show 0 ≤ C by nlinarith [ show ( n : ℝ ) ^ ( -1 + -K ) > 0 by positivity, show ( n : ℝ ) ^ ( -1 + -m ) > 0 by positivity ] )
    generalize_proofs at *; (
    cases abs_cases ( ( f.coeff m : ℝ ) - g.coeff m ) <;> nlinarith [ inv_pos.mpr ( by positivity : 0 < ( n : ℝ ) ^ m ) ] ;))
  generalize_proofs at *; (
  -- Dividing both sides by $n^{-(m+1)}$, we get $|(f - g).coeff m| * n \leq C + C'$.
  have h_div : ∀ᶠ n : ℕ in atTop, n ∈ S → |(f - g).coeff m| * (n : ℝ) ≤ C + C' := by
    filter_upwards [ h_bound, Filter.eventually_gt_atTop 0 ] with n hn hn' ; intro hn'' ; specialize hn hn'' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_add, Real.rpow_neg ] ;
    convert mul_le_mul_of_nonneg_right hn ( show ( 0 : ℝ ) ≤ n ^ ( m + 1 ) by positivity ) using 1 <;> ring_nf ; norm_num [ hn'.ne', zpow_add₀, zpow_neg ] ; ring_nf;
    · rw [ mul_assoc, mul_inv_cancel₀ ( by positivity ), mul_one ];
    · norm_num [ mul_assoc, ← zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ]
  generalize_proofs at *; (
  simp_all +decide [ Filter.frequently_atTop ];
  obtain ⟨ a, ha ⟩ := h_div; obtain ⟨ b, hb₁, hb₂ ⟩ := hS ( a + ⌈ ( C + C' ) / |( f.coeff m : ℝ ) - g.coeff m|⌉₊ + 1 ) ; specialize ha b ( by linarith ) hb₂ ; nlinarith [ Nat.le_ceil ( ( C + C' ) / |( f.coeff m : ℝ ) - g.coeff m| ), abs_pos.mpr ( show ( f.coeff m : ℝ ) - g.coeff m ≠ 0 from mod_cast hm.2.1 ), mul_div_cancel₀ ( C + C' ) ( ne_of_gt ( abs_pos.mpr ( show ( f.coeff m : ℝ ) - g.coeff m ≠ 0 from mod_cast hm.2.1 ) ) ), show ( b : ℝ ) ≥ a + ⌈ ( C + C' ) / |( f.coeff m : ℝ ) - g.coeff m|⌉₊ + 1 by exact_mod_cast hb₁ ] ;)))))

/-
Proposition 3.2 (germ coherence).  The universal quantifier over `g'` is
intentional: coherence applies to every admissible value at the nearby thread,
including either arm and every choice of witnesses.  The A/A, B/B, and mixed
interfaces are all covered by witness-independent per-order uniqueness on the common
deeper thread class; the required governance at each interface is exactly
Propositions 2.2 and 2.3.
-/
theorem part3_germ_coherence (a : ℕ → ℝ) (ha : CorrectedDef32TR' a)
    (t : ZHat) (K : ℤ) :
    ∃ Λ : ℕ, ∀ t' : ZHat, ZHat.proj Λ t' = ZHat.proj Λ t →
      ∀ g' : ℚ⸨X⸩, Part3AdmissibleGerm a t' g' →
        ∀ k : ℤ, k ≤ K → (F_a a ha t).coeff k = g'.coeff k := by
  -- By Proposition 2.3, there exists a level Λ such that for any t'agreeing with t at Λ, the GovernsAt condition holds for K.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, ∀ t' : ZHat, (ZHat.proj Λ) t' = (ZHat.proj Λ) t → ∀ g' : ℚ⸨X⸩, Part3AdmissibleGerm a t' g' → ∀ k ≤ K, (F_a a ha t).coeff k = g'.coeff k := by
    have h_gov : GovAt t (F_a a ha t) a := by
      exact part3_admissible_germ_governs a t ( F_a a ha t ) ( F_a_admissible a ha t ) |> fun h => by simpa [ F_a ] using h;
    obtain ⟨ Λ, C, hΛ ⟩ := h_gov K; use Λ; intros t' ht' g' hg' k hk; exact (by
    have := part3_admissible_germ_governs a t' g' hg' K; obtain ⟨ C', hC' ⟩ := this; exact (by
    apply part3_coeff_eq_of_common_governance a (F_a a ha t) g' (ThreadClass t' (max Λ C')) (by
    exact ZHat.frequently_ofNat_proj t' ( max Λ C' ) |> fun h => h.mono fun n hn => by simpa [ ThreadClass ] using hn;) K ⟨ C, by
      filter_upwards [ hΛ ] with n hn hn' using hn ( by simpa [ ThreadClass, ht' ] using ThreadClass.antitone t' ( le_max_left _ _ ) hn' ) ⟩ ⟨ hC'.choose, by
      exact hC'.choose_spec.mono fun n hn hn' => hn <| ThreadClass.antitone _ ( le_max_right _ _ ) hn' ⟩ k hk););
  generalize_proofs at *; (
  use Λ)

/-
Simultaneous local agreement of every coefficient below each cutoff implies
continuity into the valued Laurent-series topology.  The simultaneous quantifier is
essential: separate coefficient-wise local constancy alone does not provide a locally
uniform lower support bound.
-/
theorem continuous_laurentSeries_of_eventually_coeff_eq_below
    {X : Type*} [TopologicalSpace X] (f : X → ℚ⸨X⸩)
    (hcoeff : ∀ x : X, ∀ K : ℤ,
      ∀ᶠ y in 𝓝 x, ∀ k : ℤ, k < K → (f y).coeff k = (f x).coeff k) :
    Continuous f := by
  -- To prove continuity, we use the fact that if the coefficients of $f(y)$ and $f(x)$ agree below some $K$ for $y$ near $x$, then the difference $f(y) - f(x)$ is small in the valuation topology.
  have h_diff_small : ∀ x : X, ∀ γ : (WithZero (Multiplicative ℤ)), γ ≠ 0 → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Valued.v (f y - f x) ≤ γ := by
    intro x γ hγ;
    have := @LaurentSeries.valuation_le_iff_coeff_lt_eq_zero;
    rcases γ with ( _ | γ );
    exact False.elim <| hγ rfl;
    specialize hcoeff x ( -γ.toAdd );
    rcases mem_nhds_iff.mp hcoeff with ⟨ U, hUo, hxU, hU ⟩;
    refine' ⟨ U, hxU, hU, fun y hy => _ ⟩;
    convert this ( ℚ ) |>.2 _ using 1;
    rotate_left;
    exact -Multiplicative.toAdd γ;
    · exact fun n hn => by rw [ HahnSeries.coeff_sub, hUo hy n hn, sub_self ] ;
    · simp +decide [ WithZero.exp ];
      rfl;
  refine' continuous_iff_continuousAt.mpr _;
  intro x
  have h_cont_at : Tendsto (fun y => f y - f x) (𝓝 x) (𝓝 0) := by
    rw [ Valued.hasBasis_nhds_zero _ _ |>.tendsto_right_iff ];
    intro i hi
    obtain ⟨γ, hγ⟩ : ∃ γ : WithZero (Multiplicative ℤ), γ < i ∧ γ ≠ 0 := by
      rcases i with ( _ | i ) <;> rcases hi with ( _ | hi ) <;> norm_cast at *;
      exact ⟨ some ( i * Multiplicative.ofAdd ( -1 ) ), by exact WithZero.coe_lt_coe.mpr ( by simp +decide ), by simp +decide ⟩;
    rcases h_diff_small x γ hγ.2 with ⟨ U, hUo, hxU, hU ⟩ ; filter_upwards [ IsOpen.mem_nhds hUo hxU ] with y hy using lt_of_le_of_lt ( hU y hy ) hγ.1;
  simpa using h_cont_at.add_const ( f x )

/-- Theorem 3.3: the coherent selected germs form a continuous family. -/
noncomputable def part3ContinuousFamily (a : ℕ → ℝ) (ha : CorrectedDef32TR' a) :
    C(ZHat, ℚ⸨X⸩) :=
  ⟨F_a a ha, by
    apply continuous_laurentSeries_of_eventually_coeff_eq_below
    intro t K
    obtain ⟨Λ, hΛ⟩ := part3_germ_coherence a ha t K
    filter_upwards [ZHat.cylinder_mem_nhds t Λ] with t' ht'
    intro k hk
    exact (hΛ t' ht' (F_a a ha t') (F_a_admissible a ha t') k hk.le).symm⟩

/-- Theorem 3.3 in existential form. -/
theorem part3_continuous_family (a : ℕ → ℝ) (ha : CorrectedDef32TR' a) :
    ∃ F : C(ZHat, ℚ⸨X⸩), ∀ t, F t = F_a a ha t := by
  exact ⟨part3ContinuousFamily a ha, fun _ => rfl⟩

end QPCF