import Gamma.Structure
import Forward.Part2
import Forward.Part3

/-! # γ₁: parametrized witness-form definitions and immediate regressions -/

namespace QPCF.Gamma

open Filter Topology
open scoped BigOperators LaurentSeries
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (B : GoverningStructure)

/-- Poincaré governance at a free `B`-ultrafilter, in witness form. -/
def GovAtGamma (U : gammaRemainder B) (g : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, ∃ C : ℝ, ∃ S : BSet B, U.1.Mem S ∧
    ∀ n ∈ S.1, 1 ≤ n →
      |a n - QPCF.pval g N n| ≤ C * (n : ℝ) ^ (-(N + 1))

/-- Arm A through depth `m`, with an explicit selected `B`-set. -/
def ArmAGamma (a : ℕ → ℝ) (U : gammaRemainder B) (m : ℕ) : Prop :=
  ∃ S : BSet B, U.1.Mem S ∧ ∃ p : Fin (m + 1) → Polynomial ℚ,
    (∀ j, ∀ᶠ n in atTop, n ∈ S.1 →
      QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ j, ∀ n ∈ S.1, 1 ≤ n → ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j, 1 ≤ j.1 → ∀ᶠ n in atTop, n ∈ S.1 → 1 ≤ (p j).eval (n : ℚ))

/-- Sum-form condition (C), with a witness selected at every budget. -/
def CondCGamma (a : ℕ → ℝ) (U : gammaRemainder B) : Prop :=
  ∀ D : ℕ, ∃ m : ℕ, ∃ S : BSet B, U.1.Mem S ∧
    ∃ p : Fin (m + 1) → Polynomial ℚ,
      (∀ j, ∀ᶠ n in atTop, n ∈ S.1 →
        QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j, ∀ n ∈ S.1, 1 ≤ n → ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j, 1 ≤ j.1 → ∀ᶠ n in atTop, n ∈ S.1 → 1 ≤ (p j).eval (n : ℚ)) ∧
      D ≤ ∑ j, (p j).natDegree

/-- Value-form terminating arm, with a selected witness at every accuracy. -/
def ArmBGamma (a : ℕ → ℝ) (U : gammaRemainder B) : Prop :=
  ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ ∀ k : ℕ, ∃ S : BSet B, U.1.Mem S ∧
    ∀ᶠ n in atTop, n ∈ S.1 → Q.eval (n : ℚ) ≠ 0 ∧
      |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))|
        ≤ (n : ℝ) ^ (-(k : ℤ))

/-- Resolution at a free `B`-ultrafilter. -/
def ResolvedGamma (a : ℕ → ℝ) (U : gammaRemainder B) : Prop :=
  ArmBGamma B a U ∨ ((∀ m, ArmAGamma B a U m) ∧ CondCGamma B a U)

/-- The parametrized resolution space. -/
def SGamma : Set (ℕ → ℝ) := {a | ∀ U : gammaRemainder B, ResolvedGamma B a U}

/-- Governance by a continuous family on the free spectrum. -/
def GovGamma (F : C(gammaRemainder B, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ U, GovAtGamma B U (F U) a

/-- The parametrized continuously governed space. -/
def SGovGamma : Set (ℕ → ℝ) :=
  {a | ∃ F : C(gammaRemainder B, ℚ⸨X⸩), GovGamma B F a}

/-
Tracking polynomials are canonical: intersect the two selected witnesses
and pin on their infinite intersection.
-/
theorem armAGamma_polynomial_canonical
    {a : ℕ → ℝ} {U : gammaRemainder B} {m : ℕ}
    {S S' : BSet B} (hS : U.1.Mem S) (hS' : U.1.Mem S')
    {p p' : Fin (m + 1) → Polynomial ℚ}
    (hp : ∀ j, ∀ᶠ n in atTop, n ∈ S.1 →
      QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ))
    (hp' : ∀ j, ∀ᶠ n in atTop, n ∈ S'.1 →
      QPCF.realPQ j.1 (a n) = (((p' j).eval (n : ℚ) : ℚ) : ℝ)) :
    p = p' := by
      ext j;
      -- Since these two polynomials agree on infinitely many points, they must be equal.
      have h_poly_eq_infinitely_often : ∀ᶠ n in atTop, n ∈ S.1 → n ∈ S'.1 → Polynomial.eval (n : ℚ) (p j) = Polynomial.eval (n : ℚ) (p' j) := by
        filter_upwards [ hp j, hp' j ] with n hn hn' using fun hnS hnS' => by rw [ ← @Rat.cast_inj ℝ ] ; aesop;
      have h_poly_eq_infinitely_often : Set.Infinite {n : ℕ | n ∈ S.1 ∧ n ∈ S'.1} := by
        convert QPCF.Gamma.mem_infinite B U ⟨ S.1 ∩ S'.1, B.inter_mem S.2 S'.2 ⟩ ( U.1.inter_mem hS hS' ) using 1;
      have h_poly_eq_infinitely_often : Set.Infinite {n : ℚ | Polynomial.eval n (p j) = Polynomial.eval n (p' j)} := by
        rw [ Filter.eventually_atTop ] at *;
        rename_i k hk;
        exact Set.infinite_of_forall_exists_gt fun n => by rcases h_poly_eq_infinitely_often.exists_gt ( ⌈n⌉₊ + hk.choose ) with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, by simpa using hk.choose_spec m ( by linarith ) hm₁.1 hm₁.2, by linarith [ Nat.le_ceil n, show ( m : ℚ ) ≥ ⌈n⌉₊ + hk.choose + 1 by exact_mod_cast hm₂ ] ⟩ ;
      exact congr_arg ( fun q => Polynomial.coeff q _ ) ( Classical.not_not.1 fun h => h_poly_eq_infinitely_often <| Set.Finite.subset ( p j - p' j |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by simp_all +decide [ sub_eq_iff_eq_add ] )

/-- Restriction of a free ultrafilter along an inclusion of governing structures. -/
def restrict {B B' : GoverningStructure} (h : ∀ S, S ∈ B → S ∈ B')
    (U : gammaRemainder B') : gammaRemainder B := by
  refine ⟨{ Mem := fun S => U.1.Mem ⟨S.1, h S.1 S.2⟩
            empty_not_mem := ?_
            inter_mem := ?_
            superset_mem := ?_
            decisive := ?_ }, ?_⟩
  · exact U.1.empty_not_mem
  · intro S T hS hT
    exact U.1.inter_mem hS hT
  · intro S T hST hS
    exact U.1.superset_mem hST hS
  · intro S
    exact U.1.decisive ⟨S.1, h S.1 S.2⟩
  · intro S hS
    exact U.2 ⟨S.1, h S.1 S.2⟩ hS

/-
A tracking polynomial equal to a constant on a selected witness is constant.
-/
theorem natDegree_eq_zero_of_eventually_eq_const
    (U : gammaRemainder B) (S : BSet B) (hS : U.1.Mem S)
    (p : Polynomial ℚ) (c : ℝ)
    (hp : ∀ᶠ n in atTop, n ∈ S.1 → (((p.eval (n : ℚ) : ℚ) : ℝ)) = c) :
    p.natDegree = 0 := by
      contrapose! hp;
      -- Since $p$ is not constant, there exists an $N$ such that for all $n \geq N$, $p(n) \neq c$.
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ((p.eval (n : ℚ) : ℚ) : ℝ) ≠ c := by
        have h_inf_roots : Set.Finite {n : ℚ | Polynomial.eval n p = c} := by
          by_cases hc : ∃ q : ℚ, c = q;
          · obtain ⟨ q, rfl ⟩ := hc;
            refine' Set.Finite.subset ( p - Polynomial.C q |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) _;
            intro n hn; simp_all +decide [ sub_eq_iff_eq_add ] ;
            exact fun h => hp <| by rw [ h, Polynomial.natDegree_C ] ;
          · exact Set.finite_empty.subset fun x hx => hc ⟨ _, hx.symm ⟩;
        obtain ⟨ N, hN ⟩ := h_inf_roots.bddAbove;
        exact ⟨ ⌊N⌋₊ + 1, fun n hn h => not_lt_of_ge ( hN h ) ( Nat.lt_of_floor_lt hn ) ⟩;
      have h_inf : Set.Infinite {n : ℕ | n ∈ S.1 ∧ n ≥ N} := by
        exact Set.Infinite.mono ( by aesop_cat ) ( Set.Infinite.diff ( QPCF.Gamma.mem_infinite B U S hS ) ( Set.finite_Iio N ) );
      exact Filter.frequently_atTop.mpr fun n => by rcases h_inf.exists_gt n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁.1, hN m hm₁.2 ⟩ ;

/-
Condition (C) cannot hold for a constant sequence.
-/
theorem not_condCGamma_const (c : ℝ) (U : gammaRemainder B) :
    ¬ CondCGamma B (fun _ => c) U := by
      intro h; specialize h 1; obtain ⟨ m, S, hS_mem, p, hp, hp', hp'', hp''' ⟩ := h; simp_all +decide [ Finset.sum_range_succ' ] ;
      -- Apply natDegree_eq_zero_of_eventually_eq_const to each polynomial p j.
      have h_deg_zero : ∀ j : Fin (m + 1), (p j).natDegree = 0 := by
        intro j; specialize hp j; obtain ⟨ N, hN ⟩ := hp; exact natDegree_eq_zero_of_eventually_eq_const B U S hS_mem ( p j ) ( realPQ j.1 c ) ( Filter.eventually_atTop.mpr ⟨ N, fun n hn hnS => by simpa using hN n hn hnS |> Eq.symm ⟩ ) ;
      aesop

/-
A value-form arm for a constant sequence forces that constant to be rational.
-/
theorem isRat_of_armBGamma_const (c : ℝ) (U : gammaRemainder B)
    (h : ArmBGamma B (fun _ => c) U) : ¬ Irrational c := by
      by_contra h_irr;
      obtain ⟨ P, Q, hQ, h ⟩ := h;
      -- Consider two cases: $\deg P > \deg Q$ and $\deg P \leq \deg Q$.
      by_cases h_deg : P.degree > Q.degree;
      · -- If $\deg P > \deg Q$, then $P(n)/Q(n) \to \infty$ as $n \to \infty$.
        have h_poly_div_inf : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop Filter.atTop ∨ Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop Filter.atBot := by
          have h_poly_div_inf : Filter.Tendsto (fun x : ℚ => ((P.eval x : ℚ) : ℝ) / ((Q.eval x : ℚ) : ℝ)) Filter.atTop Filter.atTop ∨ Filter.Tendsto (fun x : ℚ => ((P.eval x : ℚ) : ℝ) / ((Q.eval x : ℚ) : ℝ)) Filter.atTop Filter.atBot := by
            have := Polynomial.div_tendsto_atTop_of_degree_gt P Q h_deg; ( have := Polynomial.div_tendsto_atBot_of_degree_gt P Q h_deg; norm_cast at *; );
            by_cases h : 0 ≤ P.leadingCoeff / Q.leadingCoeff <;> simp_all +decide [ Filter.tendsto_atTop_atTop, Filter.tendsto_atTop_atBot ];
            · left; intro b; rcases ‹∀ b : ℚ, ∃ i : ℚ, ∀ a : ℚ, i ≤ a → b ≤ Polynomial.eval a P / Polynomial.eval a Q› ( ⌈b⌉₊ : ℚ ) with ⟨ i, hi ⟩ ; exact ⟨ i, fun a ha => by exact le_trans ( Nat.le_ceil _ ) ( mod_cast hi a ha ) ⟩ ;
            · right;
              intro b; rcases exists_rat_lt b with ⟨ q, hq ⟩ ; rcases this ( le_of_lt h ) q with ⟨ i, hi ⟩ ; exact ⟨ i, fun a ha => by exact le_trans ( mod_cast hi a ha ) ( mod_cast hq.le ) ⟩ ;
          exact Or.imp ( fun h => h.comp tendsto_natCast_atTop_atTop ) ( fun h => h.comp tendsto_natCast_atTop_atTop ) h_poly_div_inf;
        obtain ⟨ S, hS_mem, hS ⟩ := h 1;
        have h_contra : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) (Filter.atTop ⊓ Filter.principal S.1) (nhds c) := by
          rw [ Metric.tendsto_nhds ];
          intro ε hε; rw [ Filter.eventually_inf_principal ] ; filter_upwards [ hS, Filter.eventually_gt_atTop ⌈ε⁻¹⌉₊ ] with n hn hn' hn''; simp_all +decide [ abs_sub_comm, dist_eq_norm ] ;
          exact hn.2.trans_lt ( inv_lt_of_inv_lt₀ hε <| Nat.lt_of_ceil_lt hn' );
        cases' h_poly_div_inf with h_poly_div_inf h_poly_div_inf;
        · convert not_tendsto_atTop_of_tendsto_nhds h_contra <| h_poly_div_inf.mono_left inf_le_left using 1;
          refine' Filter.neBot_iff.mpr _;
          simp +decide [ Filter.inf_principal_eq_bot ];
          exact fun n => by rcases Set.Infinite.exists_gt ( QPCF.Gamma.mem_infinite B U S hS_mem ) n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁ ⟩ ;
        · have h_contra : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) (Filter.atTop ⊓ Filter.principal S.1) Filter.atBot := by
            exact h_poly_div_inf.mono_left inf_le_left;
          convert not_tendsto_atBot_of_tendsto_nhds ‹_› h_contra using 1;
          refine' Filter.neBot_iff.mpr _;
          simp +decide [ Filter.inf_principal_eq_bot ];
          exact fun n => by rcases Set.Infinite.exists_gt ( QPCF.Gamma.mem_infinite B U S hS_mem ) n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁ ⟩ ;
      · -- If $\deg P \leq \deg Q$, then $P(n)/Q(n)$ tends to a rational number $r$ as $n$ tends to infinity.
        obtain ⟨ r, hr ⟩ : ∃ r : ℚ, Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds r) := by
          by_cases h_deg_eq : P.degree = Q.degree;
          · have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q; simp_all +decide [ Polynomial.degree_eq_natDegree hQ ] ;
            exact ⟨ P.leadingCoeff / Q.leadingCoeff, by exact tendsto_iff_dist_tendsto_zero.mpr <| by simpa [ Rat.dist_eq ] using tendsto_iff_dist_tendsto_zero.mp <| this.comp tendsto_natCast_atTop_atTop ⟩;
          · have h_lim : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
              have := Polynomial.div_tendsto_atTop_zero_of_degree_lt ( P.map ( algebraMap ℚ ℝ ) ) ( Q.map ( algebraMap ℚ ℝ ) ) ?_ <;> simp_all +decide [ Polynomial.degree_map ];
              · convert this.comp tendsto_natCast_atTop_atTop using 2 ; norm_num [ Polynomial.aeval_def ];
              · exact lt_of_le_of_ne h_deg h_deg_eq;
            exact ⟨ 0, by simpa using h_lim ⟩;
        -- Since $|c - P(n)/Q(n)| \leq 1/n$ for all $n \in S$, and $S$ is infinite, we have that $c = r$.
        have h_eq : c = r := by
          obtain ⟨ S, hS_mem, hS ⟩ := h 1;
          have h_eq : Filter.Tendsto (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) (Filter.atTop ⊓ Filter.principal S.1) (nhds c) := by
            rw [ Metric.tendsto_nhds ] at *;
            intro ε hε; rw [ Filter.eventually_inf_principal ] ; filter_upwards [ hS, Filter.eventually_gt_atTop ⌈ε⁻¹⌉₊ ] with n hn hn' hn''; simp_all +decide [ abs_sub_comm, dist_eq_norm ] ;
            exact hn.2.trans_lt ( inv_lt_of_inv_lt₀ hε <| Nat.lt_of_ceil_lt hn' );
          convert tendsto_nhds_unique h_eq ( hr.mono_left inf_le_left ) using 1;
          refine' Filter.neBot_iff.mpr _;
          simp +decide [ Filter.inf_principal_eq_bot ];
          exact fun n => by rcases Set.Infinite.exists_gt ( QPCF.Gamma.mem_infinite B U S hS_mem ) n with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, hm₂.le, hm₁ ⟩ ;
        aesop

/-- R1: the constant-one sequence is resolved for every governing structure. -/
theorem regression_one_mem_SGamma : (fun _ : ℕ => (1 : ℝ)) ∈ SGamma B := by
  refine' fun U => Or.inl ⟨ 1, 1, by norm_num, fun k => _ ⟩;
  refine' ⟨ _, U.1.univ_mem, _ ⟩ ; norm_num

/-
R2: the irrational constant `√2` is excluded for every governing structure.
-/
theorem regression_sqrtTwo_not_mem_SGamma :
    (fun _ : ℕ => Real.sqrt 2) ∉ SGamma B := by
      intro h;
      convert @not_condCGamma_const B ( Real.sqrt 2 ) ( Classical.choice inferInstance ) ?_;
      obtain ⟨ F, hF ⟩ := h ( Classical.choice inferInstance );
      · obtain ⟨ Q, hQ, hQ' ⟩ := hF;
        have := isRat_of_armBGamma_const B ( Real.sqrt 2 ) ( Classical.choice inferInstance ) ⟨ F, Q, hQ, hQ' ⟩ ; norm_num at this;
      · tauto

/-
Monotonicity under enlargement of the governing structure.
-/
theorem SGamma_mono {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') : SGamma B ⊆ SGamma B' := by
      intro a ha U;
      specialize ha ( QPCF.Gamma.restrict h U );
      cases ha;
      · obtain ⟨ P, Q, hQ, h ⟩ := ‹ArmBGamma B a ( restrict h U ) ›;
        refine' Or.inl ⟨ P, Q, hQ, fun k => _ ⟩;
        obtain ⟨ S, hS₁, hS₂ ⟩ := h k;
        exact frequently_principal.mp fun a => a hS₁ hS₂
      · refine' Or.inr ⟨ _, _ ⟩;
        · intro m
          obtain ⟨S, hS_mem, p, hp⟩ := (‹(∀ m, ArmAGamma B a (restrict h U) m) ∧ CondCGamma B a (restrict h U)›.left m);
          refine' ⟨ ⟨ S.1, h S.1 S.2 ⟩, hS_mem, p, _, _, _ ⟩ <;> aesop;
        · intro D;
          obtain ⟨ m, S, hS, p, hp₁, hp₂, hp₃, hp₄ ⟩ := ‹ ( ∀ m : ℕ, ArmAGamma B a ( restrict h U ) m ) ∧ CondCGamma B a ( restrict h U ) ›.2 D;
          refine' ⟨ m, ⟨ S.1, h S.1 S.2 ⟩, _, p, _, _, _, hp₄ ⟩ <;> aesop

end QPCF.Gamma