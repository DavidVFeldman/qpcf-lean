import Beta.Forward
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # β₁ regression suite -/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false

/-- R1: the constant-one sequence is resolved everywhere by the value-form arm. -/
theorem regression_R1_one_mem_SBeta : (fun _ : ℕ => (1 : ℝ)) ∈ SBeta := by
  intro U
  left
  refine ⟨1, 1, by norm_num, fun k => ⟨Set.univ, U.1.univ_mem, ?_⟩⟩
  filter_upwards with n
  intro hn
  exact ⟨by simp, by simp⟩

/-
A tracking polynomial for a constant sequence is constant when its witness set
belongs to a free ultrafilter.
-/
theorem natDegree_eq_zero_of_eventually_eq_const_on_mem
    (U : Remainder) (S : Set ℕ) (hS : S ∈ U.1)
    (p : Polynomial ℚ) (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, n ∈ S → (((p.eval (n : ℚ) : ℚ) : ℝ)) = c) :
    p.natDegree = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n ∈ S → (p.eval (n : ℚ) : ℚ) = (p.eval (N : ℚ) : ℚ) := by
    obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp h;
    -- Since S is infinite, there exists some n ≥ N such that n ∈ S.
    obtain ⟨n, hn₁, hn₂⟩ : ∃ n ≥ N, n ∈ S := by
      have := mem_infinite ( U := U ) hS;
      exact Exists.elim ( this.exists_gt N ) fun n hn => ⟨ n, hn.2.le, hn.1 ⟩;
    exact ⟨ n, fun m hm₁ hm₂ => by have := hN m ( by linarith ) hm₂; have := hN n ( by linarith ) hn₂; aesop ⟩;
  have h_inf : Set.Infinite {n : ℕ | n ≥ N ∧ n ∈ S} := by
    exact Set.infinite_of_forall_exists_gt fun n => by rcases QPCF.Beta.mem_infinite U ( Filter.mem_of_superset hS ( Set.Subset.refl _ ) ) |> Set.Infinite.exists_gt <| n + N with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, ⟨ by linarith, hm₁ ⟩, by linarith ⟩ ;
  have h_const : p = Polynomial.C (p.eval (N : ℚ)) := by
    have h_const : Set.Infinite {n : ℚ | p.eval n = p.eval (N : ℚ)} := by
      exact Set.infinite_of_forall_exists_gt fun x => by rcases h_inf.exists_gt ⌈x⌉₊ with ⟨ n, hn₁, hn₂ ⟩ ; exact ⟨ n, by simpa using hN n hn₁.1 hn₁.2, Nat.lt_of_ceil_lt hn₂ ⟩ ;
    exact Classical.not_not.1 fun h => h_const <| Set.Finite.subset ( p - Polynomial.C ( Polynomial.eval ( N : ℚ ) p ) |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by simp_all +decide [ sub_eq_iff_eq_add ] ;
  rw [ h_const, Polynomial.natDegree_C ]

/-
Sum-form condition (C) fails for a constant sequence at every free ultrafilter.
-/
theorem not_condCU_const (c : ℝ) (U : Remainder) :
    ¬ CondCU (fun _ => c) U := by
  intro hCU
  obtain ⟨m, S, hS, p, hp⟩ := hCU 1;
  -- Apply natDegree_eq_zero_of_eventually_eq_const_on_mem to each p j.
  have h_deg_zero : ∀ j : Fin (m + 1), (p j).natDegree = 0 := by
    intro j
    apply natDegree_eq_zero_of_eventually_eq_const_on_mem U S hS (p j) (realPQ j.1 c) (by
    filter_upwards [ hp.1 j ] with n hn hn' using hn hn' ▸ rfl);
  aesop

/-
The value-form arm for a constant sequence forces the constant to be rational.
-/
theorem isRat_of_armBU_const (c : ℝ) (U : Remainder)
    (h : ArmBU (fun _ => c) U) : ¬ Irrational c := by
  revert h;
  rintro ⟨ P, Q, hQ, h ⟩ hc_irr
  obtain ⟨ S, hS, h_const ⟩ : ∃ S : Set ℕ, S ∈ U.1 ∧ ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |c - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ C * (n : ℝ) ^ (-1 : ℤ) := by
    obtain ⟨ S, hS₁, hS₂ ⟩ := h 1; exact ⟨ S, hS₁, 1, by filter_upwards [ hS₂ ] with n hn hn' using by simpa using hn hn' |>.2 ⟩ ;
  -- By the properties of polynomial degrees and roots, we know that if $P(n)/Q(n)$ converges to $c$, then $c$ must be rational.
  have h_rat_lim : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) (Filter.atTop ⊓ Filter.principal S) (nhds c) := by
    obtain ⟨ C, hC ⟩ := h_const;
    rw [ Metric.tendsto_nhds ];
    intro ε hε; rw [ Filter.eventually_inf_principal ] ; filter_upwards [ hC, Filter.eventually_gt_atTop ⌈ε⁻¹ * C⌉₊ ] with n hn hn' ; simp_all +decide [ dist_eq_norm' ] ;
    intro hnS; refine lt_of_le_of_lt ( hn hnS ) ?_; rw [ mul_inv_lt_iff₀ ] <;> nlinarith [ Nat.lt_of_ceil_lt hn', inv_pos.mpr hε, mul_inv_cancel₀ hε.ne', show ( n : ℝ ) ≥ ⌈ε⁻¹ * C⌉₊ + 1 by exact_mod_cast hn' ] ;
  -- Consider the three cases for the degrees of P and Q.
  by_cases h_deg : P.degree < Q.degree;
  · have h_lim_zero : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
      have := Polynomial.div_tendsto_atTop_zero_of_degree_lt ( Polynomial.map ( algebraMap ℚ ℝ ) P ) ( Polynomial.map ( algebraMap ℚ ℝ ) Q ) ?_ <;> simp_all +decide [ Polynomial.degree_map ];
      convert this.comp tendsto_natCast_atTop_atTop using 2 ; norm_num [ Polynomial.aeval_def ];
    convert absurd ( tendsto_nhds_unique h_rat_lim <| h_lim_zero.mono_left inf_le_left ) ( by aesop ) using 1;
    refine' Filter.neBot_iff.mpr _;
    simp +decide [ Filter.inf_principal_eq_bot ];
    exact fun n => by rcases Set.Infinite.exists_gt ( QPCF.Beta.mem_infinite U hS ) n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁ ⟩ ;
  · by_cases h_deg : P.degree > Q.degree;
    · have h_abs_diverge : Filter.Tendsto (fun n : ℕ => |((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)|) (Filter.atTop ⊓ Filter.principal S) Filter.atTop := by
        have h_abs_diverge : Filter.Tendsto (fun n : ℕ => |((P.eval (n : ℚ) : ℚ) : ℝ)| / |((Q.eval (n : ℚ) : ℚ) : ℝ)|) Filter.atTop Filter.atTop := by
          have h_abs_diverge : Filter.Tendsto (fun x : ℚ => |((P.eval x : ℚ) : ℝ)| / |((Q.eval x : ℚ) : ℝ)|) Filter.atTop Filter.atTop := by
            have := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt ( Polynomial.map ( algebraMap ℚ ℝ ) P ) ( Polynomial.map ( algebraMap ℚ ℝ ) Q ) ; simp_all +decide [ Polynomial.degree_map ] ;
            convert this.comp ( show Filter.Tendsto ( fun x : ℚ => ( x : ℝ ) ) Filter.atTop Filter.atTop from Filter.tendsto_atTop_atTop.mpr _ ) using 2 ; norm_num [ abs_div ];
            · simp +decide [ Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range ];
              simp +decide [ Polynomial.eval_eq_sum_range ];
            · exact fun x => ⟨ ⌈x⌉, fun n hn => le_trans ( Int.le_ceil _ ) ( mod_cast hn ) ⟩
          exact h_abs_diverge.comp tendsto_natCast_atTop_atTop;
        simpa only [ abs_div ] using h_abs_diverge.mono_left inf_le_left;
      convert not_tendsto_atTop_of_tendsto_nhds ( h_rat_lim.abs ) h_abs_diverge using 1;
      refine' Filter.neBot_iff.mpr _;
      simp +decide [ Filter.inf_principal_eq_bot ];
      exact fun n => by rcases Set.Infinite.exists_gt ( QPCF.Beta.mem_infinite U hS ) n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁ ⟩ ;
    · -- Since the degrees of P and Q are equal, the limit of P(n)/Q(n) as n tends to infinity is the ratio of their leading coefficients.
      have h_leading_coeff : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds ((P.leadingCoeff : ℝ) / (Q.leadingCoeff : ℝ))) := by
        have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq ( P.map ( algebraMap ℚ ℝ ) ) ( Q.map ( algebraMap ℚ ℝ ) ) ; simp_all +decide [ Polynomial.degree_map ] ;
        convert this ( le_antisymm h_deg ‹_› ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop using 2 ; norm_num [ Polynomial.aeval_def ];
      have h_leading_coeff_eq : c = (P.leadingCoeff : ℝ) / (Q.leadingCoeff : ℝ) := by
        convert tendsto_nhds_unique h_rat_lim ( h_leading_coeff.mono_left inf_le_left ) using 1;
        refine' Filter.neBot_iff.mpr _;
        simp +decide [ Filter.inf_principal_eq_bot ];
        exact fun n => by have := mem_infinite U hS; exact this.exists_gt n |> fun ⟨ m, hm₁, hm₂ ⟩ => ⟨ m, hm₂.le, hm₁ ⟩ ;
      exact hc_irr ⟨ P.leadingCoeff / Q.leadingCoeff, by push_cast; linarith ⟩

/-- R2: the constant `√2` sequence is excluded.  The standing nonempty instance makes
this a substantive assertion rather than an empty-domain discharge. -/
theorem regression_R2_sqrtTwo_not_mem_SBeta :
    (fun _ : ℕ => Real.sqrt 2) ∉ SBeta := by
  intro h
  let U : Remainder := Classical.choice inferInstance
  rcases h U with hB | ⟨_, hC⟩
  · exact isRat_of_armBU_const (Real.sqrt 2) U hB irrational_sqrt_two
  · exact not_condCU_const _ U hC

/-- The square-mod-4 separator sequence. -/
noncomputable def squareSeparator (n : ℕ) : ℝ := by
  classical
  exact if ∃ q : ℕ, n = q ^ 2 then 2 / n else 1 / n

/-
R4, membership half: every ultrafilter selects the squares or their complement,
and the corresponding rational value-form witness resolves the separator.
-/
theorem squareSeparator_mem_SBeta : squareSeparator ∈ SBeta := by
  intro U
  by_cases hU : {n : ℕ | ∃ q : ℕ, n = q^2} ∈ (U : Ultrafilter ℕ);
  · refine' Or.inl ⟨ 2, Polynomial.X, _, _ ⟩ <;> norm_num;
    intro k; use { n : ℕ | ∃ q : ℕ, n = q ^ 2 } ; simp_all +decide [ squareSeparator ] ;
    exact ⟨ 1, by intros; nlinarith ⟩;
  · refine' Or.inl ⟨ 1, Polynomial.X, _, _ ⟩ <;> norm_num;
    intro k;
    refine' ⟨ { n : ℕ | ¬∃ q : ℕ, n = q ^ 2 }, _, 1, _ ⟩ <;> norm_num;
    · convert U.1.compl_mem_iff_notMem.mpr hU using 1;
      aesop;
    · intro b hb hb'; unfold squareSeparator; aesop;

/-- Explicit square subsequence in the factorial cylinder based at `1`. -/
def squareSample (M k : ℕ) : ℕ := (1 + 2 * (k + 1) * M.factorial) ^ 2

/-- Explicit nonsquare subsequence in the same cylinder. -/
def nonsquareSample (M k : ℕ) : ℕ := squareSample M k + M.factorial

lemma squareSample_properties (M k : ℕ) :
    squareSample M k ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧
    (∃ q, squareSample M k = q ^ 2) ∧
    squareSample M k % 2 = 1 := by
  refine' ⟨ _, ⟨ _, rfl ⟩, _ ⟩;
  · unfold ThreadClass;
    unfold squareSample; simp +decide [ ZHat.proj, ZHat.ofNat ] ;
  · unfold squareSample; norm_num [ Nat.add_mod, Nat.mul_mod, Nat.pow_mod ] ;

lemma nonsquareSample_properties (M k : ℕ) :
    nonsquareSample M k ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧
    ¬ (∃ q, nonsquareSample M k = q ^ 2) := by
  refine' ⟨ _, fun ⟨ q, hq ⟩ => _ ⟩;
  · unfold ThreadClass;
    unfold nonsquareSample squareSample; simp +decide [ ZHat.proj, ZHat.ofNat ] ;
  · -- By definition of $nonsquareSample$, we know that $nonsquareSample M k = (1 + 2 * (k + 1) * M.factorial) ^ 2 + M.factorial$.
    have h_nonsquareSample : nonsquareSample M k = (1 + 2 * (k + 1) * M.factorial) ^ 2 + M.factorial := by
      rfl;
    -- Since $q^2 = (1 + 2 * (k + 1) * M.factorial) ^ 2 + M.factorial$, we have $q > 1 + 2 * (k + 1) * M.factorial$.
    have h_q_gt : q > 1 + 2 * (k + 1) * M.factorial := by
      nlinarith [ Nat.factorial_pos M ];
    nlinarith only [ hq, h_nonsquareSample, h_q_gt, Nat.self_le_factorial M, show k * M.factorial ≥ 0 by positivity ]

lemma squareSample_tendsto (M : ℕ) : Filter.Tendsto (squareSample M) atTop atTop := by
  refine' Filter.tendsto_atTop_atTop.2 fun x => _;
  exact ⟨ x, fun a ha => by unfold squareSample; nlinarith [ Nat.factorial_pos M, mul_pos ( Nat.succ_pos a ) ( Nat.factorial_pos M ) ] ⟩

lemma nonsquareSample_tendsto (M : ℕ) : Filter.Tendsto (nonsquareSample M) atTop atTop := by
  exact Filter.tendsto_atTop_mono ( fun k => by unfold nonsquareSample; nlinarith [ Nat.factorial_pos M ] ) ( squareSample_tendsto M )

lemma realPQ_one_one_div_nat {n : ℕ} (hn : 2 ≤ n) :
    QPCF.realPQ 1 (1 / (n : ℝ)) = n := by
  rw [QPCF.realPQ, show QPCF.realGaussIter 1 (1 / (n : ℝ)) =
    (Int.fract (1 / (n : ℝ)))⁻¹ by
      simpa using QPCF.realGaussIter_succ_fract 0 (1 / (n : ℝ))]
  have hnpos : (0 : ℝ) < n := by positivity
  have hlt : (1 : ℝ) / n < 1 := (div_lt_one hnpos).2 (by exact_mod_cast hn)
  have hfloor : ⌊(1 : ℝ) / n⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by positivity, hlt⟩
  rw [Int.fract, hfloor]
  norm_num

lemma realPQ_one_two_div_odd_nat {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    QPCF.realPQ 1 (2 / (n : ℝ)) = (n - 1) / 2 := by
  unfold realPQ;
  rw [ show realGaussIter 1 ( 2 / ( n : ℝ ) ) = ( ( 2 / ( n : ℝ ) ) ⁻¹ ) from ?_ ];
  · rcases Nat.even_or_odd' n with ⟨ k, rfl | rfl ⟩ <;> norm_num at *;
    ring_nf; norm_num;
  · convert realGaussIter_succ_fract 0 ( 2 / n ) using 1 ; ring_nf;
    rw [ show realGaussIter 0 ( ( n : ℝ ) ⁻¹ * 2 ) = ( n : ℝ ) ⁻¹ * 2 by rfl ] ; norm_num [ show ⌊ ( n : ℝ ) ⁻¹ * 2⌋ = 0 by exact Int.floor_eq_zero_iff.mpr ⟨ by positivity, by nlinarith [ ( by norm_cast : ( 3 :ℝ ) ≤ n ), mul_inv_cancel₀ ( by positivity : ( n :ℝ ) ≠ 0 ) ] ⟩, Int.fract ] ; ring;

lemma armB_square_sample_decay
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0) (M : ℕ)
    (hflat : ∀ᶠ n : ℕ in atTop,
      n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M →
      Q.eval (n : ℚ) ≠ 0 ∧
      |squareSeparator n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
        ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-2 : ℤ)) :
    (P * Polynomial.X - 2 * Q = 0 ∨
      (P * Polynomial.X - 2 * Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree) ∧
    (P * Polynomial.X - Q = 0 ∨
      (P * Polynomial.X - Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree) := by
  have h_decay_square : ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass (ZHat.ofNat 1) M → |squareSeparator n - ((P.eval (n : ℚ) : ℚ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-2 : ℤ) := by
    exact hflat.mono fun n hn hn' => hn hn' |>.2;
  have := @QPCF.expansion_order_of_eval_decay;
  constructor;
  · contrapose! this;
    refine' ⟨ P * Polynomial.X - 2 * Q, Q * Polynomial.X, _, 2, 1, _ ⟩ <;> norm_num;
    · exact hQ;
    · refine' ⟨ _, _, _, this ⟩;
      exact { n : ℕ | n ∈ ThreadClass ( ZHat.ofNat 1 ) M ∧ squareSeparator n = 2 / ( n : ℝ ) };
      · refine' Filter.frequently_atTop.mpr _;
        intro a; use ( 1 + 2 * ( a + 1 ) * M.factorial ) ^ 2; simp +decide [ ThreadClass, ZHat.proj, ZHat.ofNat ] ;
        exact ⟨ by nlinarith [ Nat.factorial_pos M, mul_pos ( Nat.succ_pos a ) ( Nat.factorial_pos M ) ], by unfold squareSeparator; norm_num [ Nat.pow_mod, Nat.mul_mod, Nat.add_mod, Nat.factorial_pos ] ⟩;
      · obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp h_decay_square;
        refine' ⟨ N + 1, fun n hn hn' => _ ⟩ ; specialize hN n ( by linarith ) hn'.1 ; simp_all +decide [ abs_le, sub_div ];
        by_cases h : Q.eval ( n : ℚ ) = 0 <;> simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
        · positivity;
        · by_cases hn : n = 0 <;> simp_all +decide [ sq, mul_assoc ];
          constructor <;> linarith;
  · specialize this ( P * Polynomial.X - Q ) ( Q * Polynomial.X );
    contrapose! this;
    refine' ⟨ _, 2, 1, { n : ℕ | n ∈ ThreadClass ( ZHat.ofNat 1 ) M ∧ ¬∃ q : ℕ, n = q ^ 2 }, _, _, this ⟩ <;> norm_num;
    · aesop;
    · refine' Filter.frequently_atTop.2 fun n => _;
      refine' ⟨ nonsquareSample M n, _, _, _ ⟩;
      · unfold nonsquareSample squareSample; nlinarith [ Nat.factorial_pos M, mul_pos ( Nat.succ_pos n ) ( Nat.factorial_pos M ) ] ;
      · exact nonsquareSample_properties M n |>.1;
      · exact fun x hx => nonsquareSample_properties M n |>.2 ⟨ x, hx ⟩;
    · obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp hflat; use N; intros n hn hn' hn''; specialize hN n hn hn'; simp_all +decide [ squareSeparator ] ;
      grind

lemma incompatible_square_sample_decay
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ¬ ((P * Polynomial.X - 2 * Q = 0 ∨
          (P * Polynomial.X - 2 * Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree) ∧
       (P * Polynomial.X - Q = 0 ∨
          (P * Polynomial.X - Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree)) := by
  by_cases hP : P * Polynomial.X - 2 * Q = 0 <;> by_cases hP' : P * Polynomial.X - Q = 0 <;> simp_all +decide [ Polynomial.natDegree_add_eq_right_of_natDegree_lt ];
  · simp_all +decide [ sub_eq_iff_eq_add ];
  · grind;
  · rw [ show P * Polynomial.X - 2 * Q = -Q by linear_combination' hP' ] ; norm_num [ hQ ];
  · contrapose! hP';
    have h_deg : Polynomial.natDegree (P * Polynomial.X - 2 * Q - (P * Polynomial.X - Q)) ≤ max (Polynomial.natDegree (P * Polynomial.X - 2 * Q)) (Polynomial.natDegree (P * Polynomial.X - Q)) := by
      exact le_trans ( Polynomial.natDegree_sub_le _ _ ) ( max_le_max ( le_rfl ) ( le_rfl ) );
    simp_all +decide [ two_mul, sub_sub ];
    cases h_deg <;> linarith

/-
No single rational function has the required second-order approximation to the
separator on a factorial cylinder based at `1`.
-/
theorem squareSeparator_not_armB_at_one :
    ¬ QPCF.ArmB squareSeparator (QPCF.ZHat.ofNat 1) := by
  intro h
  obtain ⟨P, Q, hQ, hflat⟩ := h;
  obtain ⟨ M, hM ⟩ := hflat 2;
  exact incompatible_square_sample_decay P Q hQ ( armB_square_sample_decay P Q hQ M hM )

/-
No depth-one tracking polynomial works on that cylinder: the square samples pin
it to `(X-1)/2`, while the interlaced nonsquares pin it to `X`.
-/
theorem squareSeparator_not_armA_at_one :
    ¬ QPCF.ArmA' squareSeparator (QPCF.ZHat.ofNat 1) 1 := by
  intro h
  obtain ⟨S, hS, p, hp⟩ := h;
  -- By definition of $p$, we know that for all sufficiently large $k$, $p 1 (squareSample S k) = (squareSample S k - 1) / 2$ and $p 1 (nonsquareSample S k) = nonsquareSample S k$.
  have h_poly_eq : ∀ᶠ k in Filter.atTop, (hS 1).eval (squareSample S k : ℚ) = (squareSample S k - 1) / 2 ∧ (hS 1).eval (nonsquareSample S k : ℚ) = nonsquareSample S k := by
    have h_poly_eq : ∀ᶠ k in Filter.atTop, realPQ 1 (squareSeparator (squareSample S k)) = (squareSample S k - 1) / 2 ∧ realPQ 1 (squareSeparator (nonsquareSample S k)) = nonsquareSample S k := by
      refine' Filter.eventually_atTop.mpr ⟨ 2, fun k hk => ⟨ _, _ ⟩ ⟩ <;> norm_num [ squareSeparator ] at *;
      · rw [ if_pos ⟨ 1 + 2 * ( k + 1 ) * S.factorial, rfl ⟩ ];
        convert realPQ_one_two_div_odd_nat _ _ using 1;
        · unfold squareSample; nlinarith [ Nat.factorial_pos S, mul_pos ( Nat.succ_pos k ) ( Nat.factorial_pos S ) ] ;
        · exact squareSample_properties S k |>.2.2;
      · rw [ if_neg ];
        · convert realPQ_one_one_div_nat _ using 1;
          · norm_num;
          · exact le_add_of_le_of_nonneg ( Nat.le_trans ( by nlinarith ) ( Nat.pow_le_pow_left ( show 1 + 2 * ( k + 1 ) * S.factorial ≥ 2 by nlinarith [ Nat.factorial_pos S ] ) 2 ) ) ( Nat.zero_le _ );
        · exact nonsquareSample_properties S k |>.2;
    have h_poly_eq : ∀ᶠ k in Filter.atTop, realPQ 1 (squareSeparator (squareSample S k)) = (hS 1).eval (squareSample S k : ℚ) ∧ realPQ 1 (squareSeparator (nonsquareSample S k)) = (hS 1).eval (nonsquareSample S k : ℚ) := by
      have := p 1;
      rw [ Filter.eventually_atTop ] at *;
      obtain ⟨ a, ha ⟩ := this; use a; intro b hb; exact ⟨ ha _ ( by
        unfold squareSample; nlinarith [ Nat.factorial_pos S, mul_pos ( Nat.succ_pos b ) ( Nat.factorial_pos S ) ] ; ) ( by
        exact squareSample_properties S b |>.1 ), ha _ ( by
        exact le_trans hb ( by unfold nonsquareSample squareSample; nlinarith [ Nat.factorial_pos S, mul_pos ( Nat.succ_pos b ) ( Nat.factorial_pos S ) ] ) ) ( by
        exact nonsquareSample_properties S b |>.1 ) ⟩ ;
    filter_upwards [ ‹∀ᶠ k in atTop, realPQ 1 ( squareSeparator ( squareSample S k ) ) = ( ↑ ( squareSample S k ) - 1 ) / 2 ∧ realPQ 1 ( squareSeparator ( nonsquareSample S k ) ) = ↑ ( nonsquareSample S k ) ›, h_poly_eq ] with k hk₁ hk₂ using by norm_num [ ← @Rat.cast_inj ℝ ] at *; aesop;
  -- Since $p 1$ is a polynomial, it must agree with both $(X-1)/2$ and $X$ on infinitely many points.
  have h_poly_agree : Set.Infinite {n : ℚ | (hS 1).eval n = (n - 1) / 2} ∧ Set.Infinite {n : ℚ | (hS 1).eval n = n} := by
    constructor <;> refine Set.infinite_of_forall_exists_gt ?_;
    · intro a; rcases Filter.eventually_atTop.mp h_poly_eq with ⟨ k, hk ⟩ ; use squareSample S ( k + ⌈a⌉₊ + 1 ) ; norm_num at *;
      exact ⟨ hk _ ( by linarith ) |>.1, by unfold squareSample; norm_num; nlinarith [ Nat.le_ceil a, show ( S.factorial : ℚ ) ≥ 1 from mod_cast Nat.factorial_pos S, show ( k + ⌈a⌉₊ + 1 : ℚ ) * S.factorial ≥ 1 from mod_cast Nat.mul_pos ( Nat.succ_pos _ ) ( Nat.factorial_pos S ) ] ⟩;
    · intro a; rcases Filter.eventually_atTop.mp h_poly_eq with ⟨ k, hk ⟩ ; use nonsquareSample S ( k + ⌊a⌋₊ + 1 ) ; simp_all +decide [ nonsquareSample ] ;
      exact ⟨ hk _ ( by linarith ) |>.2, by exact lt_add_of_lt_of_nonneg ( by exact lt_of_lt_of_le ( Nat.lt_floor_add_one a ) ( mod_cast by unfold squareSample; nlinarith [ Nat.factorial_pos S, mul_pos ( Nat.succ_pos ( k + ⌊a⌋₊ ) ) ( Nat.factorial_pos S ) ] ) ) ( Nat.cast_nonneg _ ) ⟩;
  -- Since $p 1$ is a polynomial, it must agree with both $(X-1)/2$ and $X$ on infinitely many points, which contradicts the fact that these two polynomials are distinct.
  have h_poly_distinct : (hS 1) = Polynomial.C (1 / 2) * (Polynomial.X - 1) ∧ (hS 1) = Polynomial.X := by
    have h_poly_distinct : ∀ p q : Polynomial ℚ, Set.Infinite {n : ℚ | p.eval n = q.eval n} → p = q := by
      exact fun p q h => Classical.not_not.1 fun hne => h <| Set.Finite.subset ( p - q |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by simp_all +decide [ sub_eq_iff_eq_add ] ;
    exact ⟨ h_poly_distinct _ _ <| h_poly_agree.1.mono fun x hx => by norm_num [ hx.out ] ; ring, h_poly_distinct _ _ <| h_poly_agree.2.mono fun x hx => by norm_num [ hx.out ] ⟩;
  exact absurd ( congr_arg ( Polynomial.eval 0 ) h_poly_distinct.2 ) ( by norm_num [ h_poly_distinct.1 ] )

/-- R4, exclusion half: the separator is not in the certified thread-relative space. -/
theorem squareSeparator_not_mem_SCF_TR' : squareSeparator ∉ QPCF.SCF_TR' := by
  intro h
  rcases h (QPCF.ZHat.ofNat 1) with hB | ⟨hA, _⟩
  · exact squareSeparator_not_armB_at_one hB
  · exact squareSeparator_not_armA_at_one (hA 1)

/-- R4 packaged with both required halves. -/
theorem regression_R4_square_separator :
    squareSeparator ∈ SBeta ∧ squareSeparator ∉ QPCF.SCF_TR' :=
  ⟨squareSeparator_mem_SBeta, squareSeparator_not_mem_SCF_TR'⟩


/-!
# β₂ regression R3

The blocks are the level sets of the 2-adic valuation.  The avoiding ultrafilter
is obtained by pushing a free ultrafilter forward along `i ↦ 2^i`; each block
then has a singleton preimage.
-/


open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false

/-- The `i`th positive 2-adic valuation block. -/
def valuationBlock (i : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ padicValNat 2 n = i}

/-- The sequence specified in R3. -/
noncomputable def valuationSequence (n : ℕ) : ℝ :=
  (padicValNat 2 n + 1 : ℕ) / (n : ℝ)

private def powTwo (i : ℕ) : ℕ := 2 ^ i

private lemma powTwo_injective : Function.Injective powTwo := by
  intro i j h
  exact (Nat.pow_right_injective (by norm_num : 1 < 2)) h

/-- The pushforward of a free ultrafilter along the powers of two is free and
avoids every individual valuation block. -/
noncomputable def avoidingValuationUltrafilter : Remainder := by
  let V : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let U : Ultrafilter ℕ := Ultrafilter.map powTwo V
  refine ⟨U, ?_⟩
  intro S hS
  change S ∈ Ultrafilter.map powTwo V
  rw [Ultrafilter.mem_map]
  apply Filter.hyperfilter_le_cofinite
  rw [Filter.mem_cofinite]
  have hf : (powTwo ⁻¹' S)ᶜ = powTwo ⁻¹' Sᶜ := by ext i; simp
  rw [hf]
  exact hS.preimage powTwo_injective.injOn

/-
The constructed free ultrafilter contains no single 2-adic block.
-/
theorem valuationBlock_not_mem_avoiding (i : ℕ) :
    valuationBlock i ∉ (avoidingValuationUltrafilter.1 : Ultrafilter ℕ) := by
  unfold QPCF.Beta.valuationBlock QPCF.Beta.avoidingValuationUltrafilter;
  simp +decide [ Set.preimage ];
  rw [ show { x | 1 ≤ powTwo x ∧ padicValNat 2 ( powTwo x ) = i } = { i } from ?_ ];
  · exact Set.Finite.notMem_hyperfilter ( Set.finite_singleton i );
  · ext x; simp [powTwo];
    exact fun h => Nat.one_le_pow _ _ ( by decide )

/-
Every member of the avoiding ultrafilter contains powers of two at
unboundedly many exponents.
-/
lemma frequently_powTwo_mem_of_mem_avoiding {S : Set ℕ}
    (hS : S ∈ (avoidingValuationUltrafilter.1 : Ultrafilter ℕ)) :
    ∃ᶠ i : ℕ in atTop, powTwo i ∈ S := by
  contrapose! hS; simp_all +decide [ Filter.frequently_atTop ] ;
  obtain ⟨ a, ha ⟩ := hS; exact fun h ↦ Set.Finite.notMem_hyperfilter ( Set.finite_iff_bddAbove.2 ⟨ a, fun x hx ↦ not_lt.1 fun contra ↦ ha x contra.le hx ⟩ ) h;

/-
The valuation sequence has the advertised logarithmic values at powers of two.
-/
lemma valuationSequence_powTwo (i : ℕ) :
    valuationSequence (powTwo i) = (i + 1 : ℕ) / (powTwo i : ℝ) := by
  unfold valuationSequence powTwo; norm_num [ padicValNat.prime_pow ] ;

/-- Exponential beats quadratic, from scratch (no Mathlib name gamble):
`(i : ℝ)^2 ≤ 16 * 2^i`. -/
private lemma sq_le_sixteen_mul_two_pow : ∀ i : ℕ, (i : ℝ) ^ 2 ≤ 16 * 2 ^ i := by
  intro i
  induction i with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> norm_num
    · have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have key : ((n : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      calc ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
        _ ≤ 2 * (n : ℝ) ^ 2 := key
        _ ≤ 2 * (16 * 2 ^ n) := by linarith
        _ = 16 * 2 ^ (n + 1) := by ring

/-- The sample ratio `(i+2)/2^i` tends to zero (squeeze against `48(i+2)/(i^2)`
would also work; direct squeeze via the quadratic bound). -/
private lemma sample_ratio_tendsto_zero :
    Tendsto (fun i : ℕ => ((i : ℝ) + 2) / 2 ^ i) atTop (nhds 0) := by
  have hup : ∀ᶠ i : ℕ in atTop,
      ((i : ℝ) + 2) / 2 ^ i ≤ (16 * ((i : ℝ) + 2)) / (i : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    have h1 : (0 : ℝ) < (i : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    rw [div_le_div_iff₀ h2 h1]
    have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    nlinarith [sq_le_sixteen_mul_two_pow i, hi']
  have hlow : ∀ᶠ i : ℕ in atTop, (0 : ℝ) ≤ ((i : ℝ) + 2) / 2 ^ i := by
    filter_upwards with i; positivity
  have hrat : Tendsto (fun i : ℕ => (16 * ((i : ℝ) + 2)) / (i : ℝ) ^ 2)
      atTop (nhds 0) := by
    -- the file's division idiom, with the concrete polynomials 16X+32 and X²
    have h := Polynomial.div_tendsto_atTop_zero_of_degree_lt
      ((Polynomial.C (16 : ℝ)) * Polynomial.X + Polynomial.C 32)
      (Polynomial.X ^ 2) (by
        simp [Polynomial.degree_X_pow]
        -- `compute_degree` or `Polynomial.degree_linear_le` chains
        )
    have := h.comp tendsto_natCast_atTop_atTop
    convert this using 2 with i
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds) hrat hlow hup


/-- `i + 1 < 2^i` for `i ≥ 2`; from scratch, no name gamble. -/
private lemma succ_lt_two_pow : ∀ i : ℕ, 2 ≤ i → i + 1 < 2 ^ i := by
  intro i hi
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hn' : n = 1 := by omega
      subst n
      norm_num
    · have h1 := ih hn
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      calc n + 1 + 1 < 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by ring

/-- Inverse of the closed `sample_ratio_tendsto_zero`: `2^i/(i+2) → ∞`.
Proved directly from it, avoiding inversion-lemma name gambles. -/
private lemma two_pow_div_tendsto_atTop :
    Tendsto (fun i : ℕ => (2 : ℝ) ^ i / ((i : ℝ) + 2)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hb : (0 : ℝ) < 1 / (max b 1) := by positivity
  filter_upwards [sample_ratio_tendsto_zero.eventually (eventually_lt_nhds hb),
    eventually_ge_atTop 0] with i hsmall _
  have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hmax : (0 : ℝ) < max b 1 := by positivity
  have h1 : ((i : ℝ) + 2) < (2 : ℝ) ^ i / (max b 1) := by
    rw [div_lt_iff₀ hpow] at hsmall
    calc
      (i : ℝ) + 2 < (1 / max b 1) * (2 : ℝ) ^ i := hsmall
      _ = (2 : ℝ) ^ i / max b 1 := by ring
  have h2 : max b 1 ≤ (2 : ℝ) ^ i / ((i : ℝ) + 2) := by
    rw [le_div_iff₀ hpos]
    have h1' := mul_lt_mul_of_pos_left h1 hmax
    have heq : max b 1 * ((2 : ℝ) ^ i / max b 1) = (2 : ℝ) ^ i := by
      field_simp
    rw [heq] at h1'
    exact le_of_lt h1'
  exact le_trans (le_max_left b 1) h2


/-- The first real partial quotient of the valuation sequence at `2^i` is the
integer part of `2^i/(i+1)`, once `i` is large. -/
lemma eventually_realPQ_one_valuationSequence_powTwo :
    ∀ᶠ i : ℕ in atTop,
      realPQ 1 (valuationSequence (powTwo i)) =
        Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2] with i hi
  set y : ℝ := valuationSequence (powTwo i) with hy
  have hval : y = ((i : ℝ) + 1) / (powTwo i : ℝ) := by
    rw [hy, valuationSequence_powTwo]; push_cast; ring
  have hnpos : (0 : ℝ) < (powTwo i : ℝ) := by
    simp [powTwo]
  have hy0 : (0 : ℝ) < y := by rw [hval]; positivity
  have hy1 : y < 1 := by
    rw [hval, div_lt_one hnpos]
    have := succ_lt_two_pow i hi
    have h2 : ((i : ℕ) + 1 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast this
    simpa [powTwo] using h2
  -- unfold realPQ exactly as `realPQ_one_one_div_nat` does
  rw [QPCF.realPQ, show QPCF.realGaussIter 1 y = (Int.fract y)⁻¹ by
    simpa using QPCF.realGaussIter_succ_fract 0 y]
  have hfloor : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨le_of_lt hy0, hy1⟩
  rw [Int.fract, hfloor]
  have hinv : (y - (0 : ℤ))⁻¹ = (powTwo i : ℝ) / ((i : ℝ) + 1) := by
    rw [hval]; push_cast; rw [sub_zero, inv_div]
  rw [hinv]
  -- identify `⌊x⌋` with `Nat.floor x` for the nonneg value
  have hxnn : (0 : ℝ) ≤ (powTwo i : ℝ) / ((i : ℝ) + 1) := by positivity
  have hfnonneg : 0 ≤ ⌊(powTwo i : ℝ) / ((i : ℝ) + 1)⌋ :=
    Int.floor_nonneg.mpr hxnn
  exact_mod_cast (Int.toNat_of_nonneg hfnonneg).symm


/-- No rational polynomial can agree frequently with the integer parts of
`2^i/(i+1)`. -/
lemma polynomial_not_floor_powTwo_div_succ (p : Polynomial ℚ) :
    ¬ ∃ᶠ i : ℕ in atTop,
      ((p.eval (powTwo i : ℚ) : ℚ) : ℝ) =
        Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) := by
  intro hfreq
  -- floor bounds, packaged once
  have hbounds : ∀ᶠ i : ℕ in atTop,
      (2 : ℝ) ^ i / ((i : ℝ) + 1) - 1
        ≤ (Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) : ℝ) ∧
      (Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) : ℝ)
        ≤ (2 : ℝ) ^ i / ((i : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with i _
    have hpow2 : (powTwo i : ℝ) = 2 ^ i := by simp [powTwo]
    have hx : (0 : ℝ) ≤ (powTwo i : ℝ) / ((i : ℝ) + 1) := by positivity
    constructor
    · have := Nat.lt_floor_add_one ((powTwo i : ℝ) / (i + 1 : ℝ))
      rw [hpow2] at *
      linarith [this]
    · have := Nat.floor_le hx
      rw [hpow2] at *
      linarith [this]
  by_cases hp : p = 0
  · -- constant zero against a floor that is eventually ≥ 1
    have hone : ∀ᶠ i : ℕ in atTop,
        (1 : ℝ) ≤ (Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) : ℝ) := by
      have hbig : ∀ᶠ i : ℕ in atTop,
          (2 : ℝ) ≤ (2 : ℝ) ^ i / ((i : ℝ) + 1) := by
        filter_upwards [two_pow_div_tendsto_atTop.eventually
          (eventually_ge_atTop 2), eventually_ge_atTop 1] with i h2 _
        have : (2 : ℝ) ^ i / ((i : ℝ) + 1) ≥ (2 : ℝ) ^ i / ((i : ℝ) + 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          · linarith
        linarith
      filter_upwards [hbounds, hbig] with i hb h2
      linarith [hb.1]
    obtain ⟨i, heq, hge⟩ := (hfreq.and_eventually hone).exists
    rw [hp] at heq
    simp at heq
    linarith [heq ▸ hge]
  · -- nondegenerate: compare growth of `p.eval(2^i)/2^i` with `≤ 1/(i+1)`
    set g : ℕ → ℝ :=
      fun i => ((p.eval (powTwo i : ℚ) : ℚ) : ℝ) / (powTwo i : ℝ) with hg
    have hgsmall : ∀ᶠ i : ℕ in atTop, ∀ hi : True,
        (((p.eval (powTwo i : ℚ) : ℚ) : ℝ) =
          Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ))) →
        |g i| ≤ 1 / ((i : ℝ) + 1) := by
      filter_upwards [hbounds, eventually_ge_atTop 2] with i hb hi _ heq
      have hpow2 : (powTwo i : ℝ) = 2 ^ i := by simp [powTwo]
      have hppos : (0 : ℝ) < (powTwo i : ℝ) := by rw [hpow2]; positivity
      have hnn : (0 : ℝ) ≤ g i := by
        rw [hg]; dsimp only
        rw [heq]
        positivity
      rw [abs_of_nonneg hnn, hg]; dsimp only
      rw [heq]
      calc
        (Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) : ℝ) / (powTwo i : ℝ)
            ≤ ((2 : ℝ) ^ i / ((i : ℝ) + 1)) / (powTwo i : ℝ) :=
          div_le_div_of_nonneg_right hb.2 (le_of_lt hppos)
        _ = 1 / ((i : ℝ) + 1) := by rw [hpow2]; field_simp
    obtain ⟨ε, hε, hlow⟩ : ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ i : ℕ in atTop, ε ≤ |g i| := by
      have hpowtend : Tendsto (fun i : ℕ => ((powTwo i : ℕ) : ℝ))
          atTop atTop := by
        have : Tendsto powTwo atTop atTop := by
          simpa [powTwo] using
            tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)
        exact tendsto_natCast_atTop_atTop.comp this
      have hfun : ∀ i : ℕ, g i =
          (((p.eval (powTwo i : ℚ) : ℚ) : ℝ)) /
            (((Polynomial.X : Polynomial ℚ).eval (powTwo i : ℚ) : ℚ) : ℝ) := by
        intro i; rw [hg]; dsimp only; norm_num
      rcases Nat.lt_or_ge 1 p.natDegree with hdeg | hdeg
      · -- degree ≥ 2: |p/X| → ∞
        have hd : (Polynomial.X : Polynomial ℚ).degree < p.degree := by
          rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hp]
          exact_mod_cast hdeg
        have ht := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt
          (p.map (algebraMap ℚ ℝ))
          ((Polynomial.X : Polynomial ℚ).map (algebraMap ℚ ℝ))
          (by simpa [Polynomial.degree_map] using hd)
          (by simp)
        refine ⟨1, one_pos, ?_⟩
        have := (ht.comp hpowtend).eventually (eventually_ge_atTop 1)
        filter_upwards [this] with i hi
        rw [hfun i]
        simpa [Polynomial.eval_map, abs_div] using hi
      · -- degree ≤ 1 with p ≠ 0; the sub-case degree 0 is a constant, which
        -- the small-bound side kills on its own; unify: degree = 1 gives a
        -- nonzero limit, degree 0 gives limit 0 but then p is a nonzero
        -- constant c and the frequent equality pins c = floor → ∞.
        rcases Nat.lt_or_ge p.natDegree 1 with hdeg0 | hdeg1
        · -- degree 0: p = C c, c ≠ 0; contradict directly, bypassing ε
          exfalso
          have hdegzero : p.natDegree = 0 := by omega
          obtain ⟨c, hpC⟩ : ∃ c : ℚ, p = Polynomial.C c := by
            exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdegzero⟩
          subst p
          have hcne : c ≠ 0 := by
            intro h; exact hp (by rw [h]; simp)
          have hbig : ∀ᶠ i : ℕ in atTop,
              |((c : ℚ) : ℝ)| + 1 ≤
                (Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ)) : ℝ) := by
            have := two_pow_div_tendsto_atTop.eventually
              (eventually_ge_atTop (|((c : ℚ) : ℝ)| + 3))
            filter_upwards [this, hbounds, eventually_ge_atTop 1]
              with i hi hb _
            have : (2 : ℝ) ^ i / ((i : ℝ) + 1)
                ≥ (2 : ℝ) ^ i / ((i : ℝ) + 2) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              · linarith
            linarith [hb.1]
          obtain ⟨i, heq, hge⟩ := (hfreq.and_eventually hbig).exists
          rw [Polynomial.eval_C] at heq
          have := heq ▸ hge
          nlinarith [le_abs_self (((c:ℚ):ℝ)), neg_abs_le (((c:ℚ):ℝ))]
        · -- degree exactly 1: limit is the nonzero leading ratio
          have hdeq : p.natDegree = 1 := le_antisymm hdeg hdeg1
          have hd : p.degree = (Polynomial.X : Polynomial ℚ).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hp, hdeq]
            norm_num
          have ht := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
            (p.map (algebraMap ℚ ℝ))
            ((Polynomial.X : Polynomial ℚ).map (algebraMap ℚ ℝ))
            (by simpa [Polynomial.degree_map] using hd)
          set a : ℝ := ((p.leadingCoeff : ℚ) : ℝ) with ha
          have hane : a ≠ 0 := by
            rw [ha]
            exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hp
          have ht' : Tendsto g atTop (nhds a) := by
            have hc := ht.comp hpowtend
            convert hc using 2
            · funext i
              rw [hg]
              simp [Polynomial.eval_map]
            · simp [ha, Polynomial.leadingCoeff_map]
          refine ⟨|a| / 2, by positivity, ?_⟩
          have := ht'.abs.eventually
            (eventually_ge_nhds (by
              have : (0:ℝ) < |a| := abs_pos.mpr hane
              linarith : |a| / 2 < |a|))
          exact this
    -- extract the contradiction: ε ≤ |g| eventually, |g| ≤ 1/(i+1) frequently
    have hsmalleps : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε := by
      have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
        (eventually_gt_atTop (1 / ε))
      filter_upwards [this, eventually_ge_atTop 1] with i hi _
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < (i:ℝ)+1)]
      rw [div_lt_iff₀ hε] at hi
      nlinarith
    obtain ⟨i, heq, himp, hlo, hsm⟩ :=
      (hfreq.and_eventually (hgsmall.and (hlow.and hsmalleps))).exists
    have h1 := himp trivial heq
    linarith [lt_of_le_of_lt h1 hsm, hlo]


/-- No rational function gives the required arbitrarily accurate approximation
on members of the avoiding ultrafilter. -/
theorem valuationSequence_not_armBU :
    ¬ ArmBU valuationSequence avoidingValuationUltrafilter := by
  rintro ⟨P, Q, hQ, hflat⟩
  obtain ⟨S, hSU, hev⟩ := hflat 2
  have hfreq := frequently_powTwo_mem_of_mem_avoiding hSU
  have hpow : Tendsto powTwo atTop atTop := by
    have : Tendsto (fun i : ℕ => 2 ^ i) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [powTwo] using this
  -- notation for the rational value
  set v : ℕ → ℝ :=
    fun n => (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) with hv
  -- ## the scaled estimate on samples: |(i+1) − 2^i · v(2^i)| ≤ 1
  have hev' : ∀ᶠ i : ℕ in atTop, powTwo i ∈ S →
      |((i : ℝ) + 1) - (powTwo i : ℝ) * v (powTwo i)| ≤ 1 := by
    have h1 := hpow.eventually hev
    filter_upwards [h1, eventually_ge_atTop 1] with i himp hi1 hiS
    obtain ⟨-, hbound⟩ := himp hiS
    have hn1 : (1 : ℝ) ≤ (powTwo i : ℝ) := by
      have : (1 : ℕ) ≤ powTwo i := Nat.one_le_two_pow
      exact_mod_cast this
    have hnpos : (0 : ℝ) < (powTwo i : ℝ) := by linarith
    have hval : valuationSequence (powTwo i) = ((i : ℝ) + 1) / (powTwo i : ℝ) := by
      rw [valuationSequence_powTwo]; push_cast; ring
    rw [hval] at hbound
    have hscale : |((i : ℝ) + 1) - (powTwo i : ℝ) * v (powTwo i)|
        = (powTwo i : ℝ) * |((i : ℝ) + 1) / (powTwo i : ℝ) - v (powTwo i)| := by
      calc
        _ = |(powTwo i : ℝ) *
            (((i : ℝ) + 1) / (powTwo i : ℝ) - v (powTwo i))| := by
              congr 1
              field_simp
        _ = |(powTwo i : ℝ)| *
            |((i : ℝ) + 1) / (powTwo i : ℝ) - v (powTwo i)| := abs_mul _ _
        _ = _ := by rw [abs_of_pos hnpos]
    rw [hscale]
    have hzpow : (powTwo i : ℝ) * (powTwo i : ℝ) ^ (-(2 : ℤ)) ≤ 1 := by
      rw [zpow_neg, ← div_eq_mul_inv]  -- n / n^2 ≤ 1 for n ≥ 1
      rw [div_le_one (by positivity)]
      calc (powTwo i : ℝ) = (powTwo i : ℝ) ^ (1 : ℤ) := by simp
        _ ≤ (powTwo i : ℝ) ^ (2 : ℤ) := by
            exact zpow_le_zpow_right₀ hn1 (by norm_num)
    calc (powTwo i : ℝ) * |((i : ℝ) + 1) / (powTwo i : ℝ) - v (powTwo i)|
        ≤ (powTwo i : ℝ) * (powTwo i : ℝ) ^ (-(2 : ℤ)) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt hnpos)
      _ ≤ 1 := hzpow
  -- ## degenerate case P = 0
  by_cases hP : P = 0
  · obtain ⟨i, hiS, himp, hi2⟩ :=
      (hfreq.and_eventually (hev'.and (eventually_ge_atTop 2))).exists
    have := himp hiS
    simp only [hP, hv, Polynomial.eval_zero, Rat.cast_zero, zero_div,
      mul_zero, sub_zero] at this
    have : ((i : ℝ) + 1) ≤ 1 := le_trans (le_abs_self _) this
    have h2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
    linarith
  -- ## nondegenerate: trichotomy via natDegree
  rcases le_or_gt (P.natDegree + 1) Q.natDegree with hdeg | hdeg
  -- ### bounded side: deg(P·X) ≤ deg Q, so n·v(n) is eventually bounded
  · have hfun : ∀ n : ℕ, (n : ℝ) * v n =
        ((((P * Polynomial.X).eval (n : ℚ) : ℚ) : ℝ) /
          ((Q.eval (n : ℚ) : ℚ) : ℝ)) := by
      intro n
      simp only [hv, Polynomial.eval_mul, Polynomial.eval_X]
      push_cast
      ring
    have hPX0 : P * Polynomial.X ≠ 0 :=
      mul_ne_zero hP Polynomial.X_ne_zero
    have hQ0 : Q ≠ 0 := hQ
    have hdegX : (P * Polynomial.X).natDegree = P.natDegree + 1 := by
      rw [Polynomial.natDegree_mul hP Polynomial.X_ne_zero,
        Polynomial.natDegree_X]
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, |(n : ℝ) * v n| ≤ B := by
      rcases lt_or_eq_of_le hdeg with hlt | heq
      · -- strict: tends to 0
        have hd : (P * Polynomial.X).degree < Q.degree := by
          rw [Polynomial.degree_eq_natDegree hPX0,
            Polynomial.degree_eq_natDegree hQ0]
          exact_mod_cast hdegX ▸ hlt
        have ht := Polynomial.div_tendsto_atTop_zero_of_degree_lt
          ((P * Polynomial.X).map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ))
          (by simpa [Polynomial.degree_map] using hd)
        have ht' := ht.comp tendsto_natCast_atTop_atTop
        refine ⟨1, ?_⟩
        have := (ht'.abs).eventually
          (eventually_le_nhds (show |(0 : ℝ)| < 1 by norm_num))
        filter_upwards [this] with n hn
        rw [hfun n]
        simpa [Polynomial.eval_map, Polynomial.eval₂_at_natCast] using hn
      · -- equal: tends to the leading-coefficient ratio c
        set c : ℝ := (((P * Polynomial.X).leadingCoeff : ℚ) : ℝ) /
          ((Q.leadingCoeff : ℚ) : ℝ) with hc
        have hd : (P * Polynomial.X).degree = Q.degree := by
          rw [Polynomial.degree_eq_natDegree hPX0,
            Polynomial.degree_eq_natDegree hQ0]
          exact_mod_cast hdegX ▸ heq
        have ht := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
          ((P * Polynomial.X).map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ))
          (by simpa [Polynomial.degree_map] using hd)
        have ht' := ht.comp tendsto_natCast_atTop_atTop
        refine ⟨|c| + 1, ?_⟩
        have := (ht'.abs).eventually
          (eventually_le_nhds (lt_add_one _))
        filter_upwards [this] with n hn
        rw [hfun n]
        -- identify the map-level leading coefficients with c, as in the R4
        -- equal-degree branch (its lines ~100–102)
        simpa [Polynomial.eval_map, Polynomial.leadingCoeff_map, hc] using hn
    obtain ⟨i, hiS, himp, hbnd, hsz⟩ :=
      (hfreq.and_eventually (hev'.and ((hpow.eventually hB).and
        ((tendsto_natCast_atTop_atTop).eventually
          (eventually_gt_atTop (B + 2)))))).exists
    have h1 := himp hiS
    have h2 : |(powTwo i : ℝ) * v (powTwo i)| ≤ B := hbnd
    have h3 : (B + 2 : ℝ) < (i : ℝ) := hsz
    have : ((i : ℝ) + 1) ≤ 1 + B := by
      have := abs_sub_abs_le_abs_sub ((i : ℝ) + 1)
        ((powTwo i : ℝ) * v (powTwo i))
      have habs : |((i : ℝ) + 1)| = (i : ℝ) + 1 := abs_of_pos (by positivity)
      nlinarith [h1, h2, abs_nonneg ((i : ℝ) + 1 - (powTwo i : ℝ) * v (powTwo i))]
    linarith
  -- ### growth side: deg Q ≤ deg P, so |v| is eventually bounded below
  · have hQP : Q.natDegree ≤ P.natDegree := by omega
    obtain ⟨ε, hε, hlow⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ |v n| := by
      rcases lt_or_eq_of_le hQP with hlt | heq
      · -- |P/Q| → ∞: the R4 divergence idiom (its lines ~85–89)
        have hd : Q.degree < P.degree := by
          rw [Polynomial.degree_eq_natDegree hP, Polynomial.degree_eq_natDegree hQ]
          exact_mod_cast hlt
        have ht := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt
          (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ))
          (by simpa [Polynomial.degree_map] using hd)
          (by simpa using hQ)
        have ht' := ht.comp tendsto_natCast_atTop_atTop
        exact ⟨1, one_pos, by
          have := ht'.eventually (eventually_ge_atTop 1)
          filter_upwards [this] with n hn
          simpa [hv, Polynomial.eval_map, abs_div] using hn⟩
      · -- equal degrees: v → c ≠ 0
        set c : ℝ := ((P.leadingCoeff : ℚ) : ℝ) / ((Q.leadingCoeff : ℚ) : ℝ)
          with hc
        have hcne : c ≠ 0 := by
          apply div_ne_zero <;>
            simpa using Polynomial.leadingCoeff_ne_zero.mpr ‹_›
        have hd : P.degree = Q.degree := by
          rw [Polynomial.degree_eq_natDegree hP, Polynomial.degree_eq_natDegree hQ]
          exact_mod_cast heq.symm
        have ht := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
          (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ))
          (by simpa [Polynomial.degree_map] using hd)
        have ht' : Tendsto (fun n : ℕ => v n) atTop (nhds c) := by
          convert ht.comp tendsto_natCast_atTop_atTop using 2 <;>
            norm_num [hv, hc, Polynomial.aeval_def]
        refine ⟨|c| / 2, by positivity, ?_⟩
        have hcpos : 0 < |c| := abs_pos.mpr hcne
        have := (ht'.abs).eventually
          (eventually_ge_nhds (a := |c|) (b := |c| / 2) (by linarith))
        filter_upwards [this] with n hn
        simpa [hv, Polynomial.eval_map, Polynomial.leadingCoeff_map, hc] using hn
    -- samples give |v(2^i)| ≤ (i+2)/2^i, eventually below ε: contradiction
    have hsmall : ∀ᶠ i : ℕ in atTop, ((i : ℝ) + 2) / 2 ^ i < ε :=
      sample_ratio_tendsto_zero.eventually (eventually_lt_nhds hε)
    obtain ⟨i, hiS, himp, hlowi, hsm⟩ :=
      (hfreq.and_eventually (hev'.and ((hpow.eventually hlow).and hsmall))).exists
    have h1 := himp hiS
    have hn1 : (1 : ℝ) ≤ (powTwo i : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hup : |v (powTwo i)| ≤ ((i : ℝ) + 2) / 2 ^ i := by
      have hnpos : (0 : ℝ) < (powTwo i : ℝ) := by linarith
      have h2 : (powTwo i : ℝ) * |v (powTwo i)| ≤ (i : ℝ) + 2 := by
        have := abs_sub_abs_le_abs_sub ((powTwo i : ℝ) * v (powTwo i))
          ((i : ℝ) + 1)
        rw [abs_mul, abs_of_pos hnpos] at this
        have habs : |((i : ℝ) + 1)| = (i : ℝ) + 1 := abs_of_pos (by positivity)
        nlinarith [h1, abs_sub_comm ((i:ℝ)+1) ((powTwo i : ℝ) * v (powTwo i))]
      have hpow2 : (powTwo i : ℝ) = 2 ^ i := by
        simp [powTwo]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ i)).2
      rw [← hpow2]
      nlinarith
    linarith [lt_of_le_of_lt hup hsm, hlowi]

/-- Already depth-one polynomial tracking fails on the avoiding ultrafilter. -/
theorem valuationSequence_not_armAU_one :
    ¬ ArmAU valuationSequence avoidingValuationUltrafilter 1 := by
  rintro ⟨S, hSU, p, htrack, -, -⟩
  have hfreq := frequently_powTwo_mem_of_mem_avoiding hSU
  have hpow : Tendsto powTwo atTop atTop := by
    simpa [powTwo] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)
  have htr := hpow.eventually (htrack ⟨1, by norm_num⟩)
  have hcomb : ∃ᶠ i : ℕ in atTop,
      ((( (p ⟨1, by norm_num⟩).eval (powTwo i : ℚ) : ℚ) : ℝ) =
        Nat.floor ((powTwo i : ℝ) / (i + 1 : ℝ))) := by
    have := hfreq.and_eventually
      (htr.and eventually_realPQ_one_valuationSequence_powTwo)
    refine this.mono ?_
    rintro i ⟨hiS, himp, hval⟩
    rw [← himp hiS, hval]
  exact polynomial_not_floor_powTwo_div_succ _ hcomb


/-- R3: the valuation-block sequence is not resolved at the avoiding
ultrafilter, hence does not belong to `SBeta`. -/
theorem regression_R3_valuation_not_mem_SBeta :
    valuationSequence ∉ SBeta := by
  intro h
  rcases h avoidingValuationUltrafilter with hB | ⟨hA, _⟩
  · exact valuationSequence_not_armBU hB
  · exact valuationSequence_not_armAU_one (hA 1)


end QPCF.Beta
