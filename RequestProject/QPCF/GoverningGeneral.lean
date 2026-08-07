import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.Profinite

/-!
# The governing-family isomorphism, general (continuous) case (Theorems 4.4 / 1.3)

This file is the **fully general form** of the paper's main isomorphism theorem.  It
generalizes the constant-family case (`RequestProject.QPCF.GoverningIso`,
`S₁/∼ ≅ Q((t))`) and the residue-class case (`RequestProject.QPCF.GoverningFamily`,
`S^(M)/∼ ≅ (ZMod M → Q((t)))`) all the way to governance by an arbitrary **continuous**
family `F : Ẑ → Q((t))` over the profinite completion `Ẑ` (`RequestProject.QPCF.Profinite`).

A real sequence `(aₙ)` is *governed* by a continuous family `F ∈ C(Ẑ, Q((t)))` when, for
every truncation order `N`, `aₙ − ∑_{k ≤ N} F(n)_k n^{-k} = O(n^{-(N+1)})`, where `F(n)`
denotes `F` evaluated at the image of `n` in `Ẑ` (Definition 3.1 / Proposition 3.7).

Main results (all sorry-free, standard axioms only):

* `GovC F a` — Poincaré governance by a continuous family.
* Uniform bounds over the compact space `Ẑ` (`coeff_uniform_bound`, `order_uniform_bound`).
* Closure under the ring operations (`GovC.zero/one/add/mul/neg`).
* Uniqueness of the governing family (`GovC.unique`), via density of `ℕ` in `Ẑ` and
  continuity of coefficient extraction.
* Realizability / surjectivity (`GovC.exists`), via a Borel-type diagonal truncation with
  uniform tail control.
* Compatibility with `∼` (`GovC.congr`, `GovC.asymEquiv_of_eq`).
* `govGenSubring`, `govGenPhi : S →+* C(Ẑ, Q((t)))`, its surjectivity and kernel.
* **`governingGenIso : (S ⧸ ker Φ) ≃+* C(Ẑ, Q((t)))`** — the ring isomorphism
  `S/∼ ≅ C(Ẑ, Q((t)))`, the fully general form of Theorems 4.4 / 1.3.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries WithZero
open WithZero

/-- **Poincaré governance by a continuous family (Definition 3.1 / Proposition 3.7).**
`(aₙ)` is governed by `F ∈ C(Ẑ, Q((t)))` if for every order `N`,
`aₙ - ∑_{k ≤ N} F(n)_k n^{-k} = O(n^{-(N+1)})`, where `F(n) = F (ofNat n)`. -/
def GovC (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval (F (ZHat.ofNat n)) N n) (-(N + 1))

/-! ## Uniform bounds over the compact space `Ẑ` -/

/-- **Uniform coefficient bound.**  A continuous family has, at each fixed exponent `k`,
uniformly bounded `k`-th coefficient over the compact space `Ẑ`. -/
theorem coeff_uniform_bound (F : C(ZHat, ℚ⸨X⸩)) (k : ℤ) :
    ∃ B : ℝ, ∀ r : ZHat, |((F r).coeff k : ℝ)| ≤ B := by
  have hcont : Continuous (fun r : ZHat => |((F r).coeff k : ℝ)|) := by
    have h2 : Continuous (fun f : ℚ⸨X⸩ => f.coeff k) :=
      (LaurentSeries.uniformContinuous_coeff k).continuous
    fun_prop
  obtain ⟨r0, -, hr0⟩ :=
    (isCompact_univ (X := ZHat)).exists_isMaxOn ⟨ZHat.ofNat 0, trivial⟩ hcont.continuousOn
  exact ⟨_, fun r => hr0 (Set.mem_univ r)⟩

/-
**Uniform order bound.**  A continuous family has a uniform lower bound on the `t`-adic
order over the compact space `Ẑ`: there is `L` with `(F r)_k = 0` for all `r` and all
`k < L`.
-/
theorem order_uniform_bound (F : C(ZHat, ℚ⸨X⸩)) :
    ∃ L : ℤ, ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0 := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : ZHat, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : ZHat, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
      have h_empty : ⋂ m : ℕ, {r : ZHat | Valued.v (F r) > WithZero.exp (m : ℤ)} = ∅ := by
        ext r
        simp [Set.mem_iInter];
        by_cases h : Valued.v ( F r ) = 0;
        · exact ⟨ 0, h.symm ▸ by simp +decide ⟩;
        · cases' h' : Valued.v ( F r ) with m hm;
          · contradiction;
          · cases' m with m hm;
            use Int.toNat m + 1;
            cases m <;> simp_all +decide [ WithZero.exp ];
            exact le_trans ( Int.negSucc_lt_zero _ |> le_of_lt ) ( by norm_num )
      contrapose! h_empty;
      apply_rules [ IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed ];
      · refine' directed_of_isDirected_le _;
        intro i j hij; intro r hr; exact lt_of_le_of_lt ( WithZero.exp_le_exp.mpr ( mod_cast hij ) ) hr;
      · intro m;
        refine' IsClosed.isCompact _;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
      · intro m;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
    use m₀;
  use -m₀;
  intro r k hk;
  have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ( D := -m₀ ) ( f := F r );
  exact this.mp ( by simpa using hm₀ r ) k hk

/-
A finite-range uniform coefficient bound: a single `B` bounding all coefficients with
exponent in `[Lb, U]` uniformly over `Ẑ`.
-/
theorem coeff_uniform_bound_range (F : C(ZHat, ℚ⸨X⸩)) (Lb U : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ZHat, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B := by
  -- By the Uniform Coefficient Bound, each coefficient is bounded.
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℝ, ∀ r : ZHat, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B k := by
    exact ⟨ fun k => Classical.choose ( coeff_uniform_bound F k ), fun r k hk₁ hk₂ => Classical.choose_spec ( coeff_uniform_bound F k ) r ⟩;
  exact ⟨ ∑ k ∈ Finset.Icc Lb U, |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r k hk₁ hk₂ => le_trans ( hB r k hk₁ hk₂ ) ( le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun x _ => abs_nonneg ( B x ) ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ⟩

/-! ## Basic closure properties -/

theorem GovC.zero : GovC (0 : C(ZHat, ℚ⸨X⸩)) (fun _ => 0) := by
  intro N
  have : (fun n => (0 : ℝ) - pval ((0 : C(ZHat, ℚ⸨X⸩)) (ZHat.ofNat n)) N n)
      = fun n => (0 : ℝ) - pval (0 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.zero N

theorem GovC.one : GovC (1 : C(ZHat, ℚ⸨X⸩)) (fun _ => 1) := by
  intro N
  have : (fun n => (1 : ℝ) - pval ((1 : C(ZHat, ℚ⸨X⸩)) (ZHat.ofNat n)) N n)
      = fun n => (1 : ℝ) - pval (1 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.one N

theorem GovC.add {F G : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G b) : GovC (F + G) (fun n => a n + b n) := by
  intro N
  have key := BigOpow.add (hf N) (hg N)
  have hEq : (fun n => (a n + b n) - pval ((F + G) (ZHat.ofNat n)) N n)
      = fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - pval (G (ZHat.ofNat n)) N n) := by
    funext n
    rw [ContinuousMap.add_apply, pval_add]; ring
  rw [hEq]; exact key

theorem GovC.neg {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ} (hf : GovC F a) :
    GovC (-F) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEq : (-a n) - pval ((-F) (ZHat.ofNat n)) N n
      = -((a n) - pval (F (ZHat.ofNat n)) N n) := by
    rw [ContinuousMap.neg_apply, pval_neg]; ring
  rw [hEq, abs_neg]; exact hn

/-
**Pointwise Cauchy-product bound** (the pointwise content of `pval_mul_sub_bigOpow`,
with the constant exposed as an explicit double sum).
-/
theorem pval_mul_sub_pointwise (f g : ℚ⸨X⸩) (N M : ℤ)
    (hM2 : N - f.order ≤ M) (hM3 : N - g.order ≤ M) (n : ℕ) (hn : 1 ≤ n) :
    |pval f M n * pval g M n - pval (f * g) N n|
      ≤ (∑ i ∈ Finset.Icc f.order M, ∑ j ∈ Finset.Icc g.order M,
          (if i + j > N then |(f.coeff i : ℝ)| * |(g.coeff j : ℝ)| else 0)) * (n : ℝ) ^ (-(N + 1)) := by
  have h_abs_diff : |pval f M n * pval g M n - pval (f * g) N n| ≤ ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, |(f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) * (if i + j > N then 1 else 0)| := by
    have h_expand : pval f M n * pval g M n - pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) * (if i + j > N then 1 else 0) := by
      rw [ pval_eq_finset_sum, pval_eq_finset_sum, pval_eq_finset_sum ];
      have h_prod : ∑ k ∈ Finset.Icc (order (f * g)) N, (f * g).coeff k * (n : ℝ) ^ (-k) = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j ≤ N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
        have h_cauchy_prod : ∀ k : ℤ, k ≤ N → (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i) * (g.coeff j) else 0 := by
          intro k hk;
          rw [ ← Finset.sum_product' ];
          rw [ ← Finset.sum_filter ];
          refine' Finset.sum_subset _ _ <;> intro x hx <;> simp_all +decide [ Finset.mem_addAntidiagonal ];
          · exact ⟨ ⟨ HahnSeries.order_le_of_coeff_ne_zero hx.1, by linarith [ HahnSeries.order_le_of_coeff_ne_zero hx.2.1 ] ⟩, ⟨ HahnSeries.order_le_of_coeff_ne_zero hx.2.1, by linarith [ HahnSeries.order_le_of_coeff_ne_zero hx.1 ] ⟩ ⟩;
          · tauto;
        rw [ Finset.sum_congr rfl fun k hk => by rw [ h_cauchy_prod k ( Finset.mem_Icc.mp hk |>.2 ) ] ];
        simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum ];
        rw [ Finset.sum_comm, Finset.sum_congr rfl ];
        intro i hi; rw [ Finset.sum_comm ] ; refine' Finset.sum_congr rfl fun j hj => _ ; split_ifs <;> simp_all +decide [ zpow_add₀, zpow_neg ] ;
        · rw [ Finset.sum_eq_single ( i + j ) ] <;> norm_num;
          · exact Or.inl ( by rw [ ← zpow_neg ] ; ring );
          · grind;
          · contrapose!;
            exact fun _ => ⟨ by exact le_trans ( HahnSeries.order_mul ( by aesop ) ( by aesop ) |> le_of_eq ) ( add_le_add ( HahnSeries.order_le_of_coeff_ne_zero ( by aesop ) ) ( HahnSeries.order_le_of_coeff_ne_zero ( by aesop ) ) ), by linarith ⟩;
        · exact Finset.sum_eq_zero fun x hx => by rw [ if_neg ( by linarith [ Finset.mem_Icc.mp hx ] ) ] ; ring;
      rw [ h_prod, Finset.sum_mul ];
      simp +decide [ Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm, zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ];
      rw [ ← Finset.sum_sub_distrib ] ; congr ; ext i ; rw [ ← Finset.sum_sub_distrib ] ; congr ; ext j ; split_ifs <;> linarith;
    exact h_expand.symm ▸ le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _ );
  refine le_trans h_abs_diff ?_;
  rw [ Finset.sum_mul _ _ _ ];
  refine' Finset.sum_le_sum fun i hi => _;
  rw [ Finset.sum_mul _ _ _ ] ; refine' Finset.sum_le_sum fun j hj => _ ; split_ifs <;> simp_all +decide [ abs_mul ];
  exact mul_le_mul_of_nonneg_left ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith ) ) ( by positivity )

/-
**The uniform Cauchy-product estimate.**  The heart of `GovC.mul`.  With a common
uniform order lower bound `L` and `M` large enough (`N ≤ M`, `N - L ≤ M`), the product of
the truncated Poincaré sums (to order `M`) agrees with the truncated product (to order `N`)
up to `O(n^{-(N+1)})`, with a constant uniform over `Ẑ`.
-/
theorem pval_mul_sub_bigOpow_uniform (F G : C(ZHat, ℚ⸨X⸩)) (N M L : ℤ)
    (hLF : ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0)
    (hLG : ∀ r : ZHat, ∀ k : ℤ, k < L → (G r).coeff k = 0)
    (hM2 : N - L ≤ M) :
    BigOpow (fun n => pval (F (ZHat.ofNat n)) M n * pval (G (ZHat.ofNat n)) M n
        - pval (F (ZHat.ofNat n) * G (ZHat.ofNat n)) N n) (-(N + 1)) := by
  -- Set the uniform constant `C` using the bounds from `coeff_uniform_bound_range`.
  obtain ⟨B, hB0, hB⟩ := coeff_uniform_bound_range F L M
  obtain ⟨B', hB0', hB'⟩ := coeff_uniform_bound_range G L M
  set C := ((Finset.Icc L M).card * (Finset.Icc L M).card : ℝ) * (B * B') with hC_def;
  -- We prove `∀ n ≥ 1, |pval (f n) M n * pval (g n) M n - pval (f n * g n) N n| ≤ C * (n:ℝ)^(-(N+1))`, then finish with `⟨C, by filter_upwards [Filter.eventually_ge_atTop 1] with n hn using ...⟩`.
  have h_bound : ∀ n ≥ 1, |pval (F (ZHat.ofNat n)) M n * pval (G (ZHat.ofNat n)) M n - pval (F (ZHat.ofNat n) * G (ZHat.ofNat n)) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    by_cases hfn : F (ZHat.ofNat n) = 0 ∨ G (ZHat.ofNat n) = 0;
    · cases hfn <;> simp +decide [ * ]; all_goals positivity;
    · have h_order : (F (ZHat.ofNat n)).order ≥ L ∧ (G (ZHat.ofNat n)).order ≥ L := by
        constructor <;> contrapose! hfn;
        · exact Or.inl <| by_contra fun h => absurd ( hLF ( ZHat.ofNat n ) _ hfn ) ( by simpa using HahnSeries.coeff_order_ne_zero h );
        · exact Or.inr <| by_contra fun h => by have := hLG ( ZHat.ofNat n ) ( order ( G ( ZHat.ofNat n ) ) ) hfn; exact absurd this ( by simp +decide [ h, coeff_order_eq_zero ] ) ;
      have h_bound : ∀ i ∈ Finset.Icc (order (F (ZHat.ofNat n))) M, ∀ j ∈ Finset.Icc (order (G (ZHat.ofNat n))) M, |((F (ZHat.ofNat n)).coeff i : ℝ)| * |((G (ZHat.ofNat n)).coeff j : ℝ)| ≤ B * B' := by
        exact fun i hi j hj => mul_le_mul ( hB _ _ ( by linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith [ Finset.mem_Icc.mp hi ] ) ) ( hB' _ _ ( by linarith [ Finset.mem_Icc.mp hj ] ) ( by linarith [ Finset.mem_Icc.mp hj ] ) ) ( by positivity ) ( by positivity );
      have h_sum_bound : ∑ i ∈ Finset.Icc (order (F (ZHat.ofNat n))) M, ∑ j ∈ Finset.Icc (order (G (ZHat.ofNat n))) M, (if i + j > N then |((F (ZHat.ofNat n)).coeff i : ℝ)| * |((G (ZHat.ofNat n)).coeff j : ℝ)| else 0) ≤ (Finset.Icc L M).card * (Finset.Icc L M).card * (B * B') := by
        refine' le_trans ( Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => _ ) _;
        use fun i j => B * B';
        · split_ifs <;> [ exact h_bound i hi j hj; exact mul_nonneg hB0 hB0' ];
        · simp +decide [ mul_assoc, mul_comm, mul_left_comm ];
          gcongr <;> omega;
      convert le_trans ( pval_mul_sub_pointwise ( F ( ZHat.ofNat n ) ) ( G ( ZHat.ofNat n ) ) N M ?_ ?_ n hn ) ( mul_le_mul_of_nonneg_right h_sum_bound <| by positivity ) using 1; all_goals linarith;
  exact ⟨ C, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => h_bound n hn ⟩ ⟩

/-
**A uniform `O`-bound for the truncated Poincaré sums of a continuous family.**
-/
theorem pval_bigOpow_uniform (F : C(ZHat, ℚ⸨X⸩)) (M L : ℤ)
    (hL : ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0) :
    BigOpow (fun n => pval (F (ZHat.ofNat n)) M n) (-L) := by
  have h_pval_finite : ∀ n : ℕ, |pval (F (ZHat.ofNat n)) M n| ≤ (∑ k ∈ Finset.Icc L M, |((F (ZHat.ofNat n)).coeff k : ℝ)| * (n : ℝ) ^ (-k)) := by
    intro n; rw [ pval_eq_finset_sum ] ; simp +decide ;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
    rotate_left;
    exact Finset.Icc ( order ( F ( ZHat.ofNat n ) ) ) M |> Finset.filter fun k => k ≥ L;
    · exact fun x hx => Finset.mem_Icc.mpr ⟨ Finset.mem_filter.mp hx |>.2, Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) |>.2 ⟩;
    · exact fun _ _ _ => by positivity;
    · rw [ Finset.sum_filter ];
      gcongr with k hk;
      by_cases hk' : k ≥ L <;> simp [ hk' ];
      rw [ hL ( ZHat.ofNat n ) k (by omega) ]; simp
  obtain ⟨ B, hB₀, hB ⟩ := coeff_uniform_bound_range F L M;
  have h_sum_bound : ∀ n : ℕ, n ≥ 1 → |pval (F (ZHat.ofNat n)) M n| ≤ (∑ k ∈ Finset.Icc L M, B * (n : ℝ) ^ (-L)) := by
    exact fun n hn => le_trans ( h_pval_finite n ) ( Finset.sum_le_sum fun k hk => mul_le_mul ( hB _ _ ( Finset.mem_Icc.mp hk |>.1 ) ( Finset.mem_Icc.mp hk |>.2 ) ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk |>.1, Finset.mem_Icc.mp hk |>.2 ] ) ) ( by positivity ) ( by positivity ) );
  refine ⟨ ∑ k ∈ Finset.Icc L M, B, ?_ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using le_trans ( h_sum_bound n hn ) ( by rw [ Finset.sum_mul _ _ _ ] )

theorem GovC.mul {F G : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G b) : GovC (F * G) (fun n => a n * b n) := by
  obtain ⟨ LF, hLF ⟩ := order_uniform_bound F
  obtain ⟨ LG, hLG ⟩ := order_uniform_bound G
  set L := min LF LG with hL_def;
  intro N
  set M := max N (max (N - L) 1) with hM_def;
  convert BigOpow.add ( BigOpow.add ( BigOpow.add ( pval_mul_sub_bigOpow_uniform F G N M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ( by omega ) ) ( BigOpow.mul ( pval_bigOpow_uniform F M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( pval_bigOpow_uniform G M L ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) using 1;
  ext; ring!;

/-! ## Uniqueness -/

/-- On `Q((t))`, the fibre `{g | g.coeff k = c}` of coefficient extraction is a
neighbourhood of any point `f₀` with `f₀.coeff k = c` (coefficient extraction is locally
constant in the `t`-adic topology). -/
theorem coeff_fiber_nhds (k : ℤ) (f₀ : ℚ⸨X⸩) :
    {g : ℚ⸨X⸩ | g.coeff k = f₀.coeff k} ∈ 𝓝 f₀ := by
  have hsub : {g : ℚ⸨X⸩ | Valued.v (g - f₀) ≤ exp (-(k + 1))} ⊆ {g : ℚ⸨X⸩ | g.coeff k = f₀.coeff k} := by
    intro g hg
    exact LaurentSeries.eq_coeff_of_valuation_sub_lt ℚ hg (by omega)
  refine Filter.mem_of_superset ?_ hsub
  have hcont : Continuous (fun g : ℚ⸨X⸩ => g - f₀) := by fun_prop
  have hball : IsOpen {x : ℚ⸨X⸩ | Valued.v x ≤ exp (-(k + 1))} :=
    Valued.isOpen_closedBall ℚ⸨X⸩ (exp_ne_zero (a := -(k + 1)))
  exact (hball.preimage hcont).mem_nhds (by simp)

/-- Pullback of `coeff_fiber_nhds` along a continuous family `H : Ẑ → Q((t))`. -/
theorem coeff_fiber_mem_nhds (H : C(ZHat, ℚ⸨X⸩)) (k : ℤ) (r₀ : ZHat) :
    {r : ZHat | (H r).coeff k = (H r₀).coeff k} ∈ 𝓝 r₀ :=
  H.continuous.continuousAt (coeff_fiber_nhds k (H r₀))

/-- The closed valuation ball pulls back to a neighbourhood on `Ẑ`. -/
theorem vball_mem_nhds (H : C(ZHat, ℚ⸨X⸩)) (r₀ : ZHat) (γ : ℤᵐ⁰) (hγ : γ ≠ 0)
    (hle : Valued.v (H r₀) ≤ γ) : {r : ZHat | Valued.v (H r) ≤ γ} ∈ 𝓝 r₀ :=
  ((Valued.isOpen_closedBall ℚ⸨X⸩ hγ).preimage H.continuous).mem_nhds hle

/-
If a continuous family `H` has the property that its truncated Poincaré sums along `ℕ`
are `O(n^{-(N+1)})` at every order `N`, then `H = 0`.  This is the analytic core of
uniqueness: it combines density of `ℕ` in `Ẑ`, the neighbourhood basis of `Ẑ`, and the
local constancy of coefficient extraction on `Q((t))`.
-/
theorem eq_zero_of_govNull (H : C(ZHat, ℚ⸨X⸩))
    (hN : ∀ N : ℤ, BigOpow (fun n => pval (H (ZHat.ofNat n)) N n) (-(N + 1))) : H = 0 := by
  -- By contradiction. Assume `H ≠ 0`. Then there is `r₀ : ZHat` with `H r₀ ≠ 0` (otherwise `H` is pointwise `0`, hence `H = 0` by `ContinuousMap.ext`).
  by_contra h_nonzero
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ZHat, H r₀ ≠ 0 := by
    exact not_forall.mp fun h => h_nonzero <| ContinuousMap.ext h;
  obtain ⟨k₀, c, hc⟩ : ∃ k₀ : ℤ, ∃ c : ℚ, c ≠ 0 ∧ (H r₀).coeff k₀ = c ∧ ∀ j < k₀, (H r₀).coeff j = 0 := by
    use (H r₀).order;
    exact ⟨ _, HahnSeries.coeff_order_ne_zero hr₀, rfl, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj ⟩;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $(H (ZHat.ofNat n)).coeff k₀ = c$ and $\forall j < k₀, (H (ZHat.ofNat n)).coeff j = 0$.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, {y : ZHat | ZHat.proj M y = ZHat.proj M r₀} ⊆ {r : ZHat | (H r).coeff k₀ = c ∧ ∀ j < k₀, (H r).coeff j = 0} := by
    have hV : {r : ZHat | (H r).coeff k₀ = c} ∩ {r : ZHat | Valued.v (H r) ≤ WithZero.exp (-k₀)} ∈ 𝓝 r₀ := by
      refine' Filter.inter_mem _ _;
      · convert coeff_fiber_mem_nhds H k₀ r₀ using 1 ; aesop;
      · apply vball_mem_nhds;
        · exact WithZero.exp_ne_zero;
        · rw [ LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ];
          exact hc.2.2;
    have := ZHat.exists_proj_subset r₀ hV;
    obtain ⟨ M, hM ⟩ := this; use M; intro y hy; specialize hM hy; simp_all +decide [ Set.subset_def ] ;
    have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ( f := H y ) ( D := k₀ ) ; aesop;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $pval (H (ZHat.ofNat n)) k₀ n = c * (n:ℝ)^(-k₀)$.
  have h_pval : ∀ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ → pval (H (ZHat.ofNat n)) k₀ n = c * (n:ℝ)^(-k₀) := by
    filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn hn' ; specialize hM hn' ; simp_all +decide [ pval_eq_finset_sum ] ;
    rw [ Finset.sum_eq_single k₀ ] <;> simp_all +decide [ Finset.sum_ite ];
    · exact fun j hj₁ hj₂ hj₃ => Or.inl <| hM.2 j <| lt_of_le_of_ne hj₂ hj₃;
    · exact fun h => False.elim <| h.not_ge <| HahnSeries.order_le_of_coeff_ne_zero <| by aesop;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ)^(-k₀) ≤ C * (n:ℝ)^(-(k₀+1))$.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, |pval (H (ZHat.ofNat n)) k₀ n| ≤ C * (n:ℝ)^(-(k₀+1)) := by
    obtain ⟨ C, hC ⟩ := hN k₀;
    use C;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ) ≤ C$.
  have h_bound : ∀ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ → |(c : ℝ)| * (n:ℝ) ≤ C := by
    filter_upwards [ h_pval, hC, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
    intro hnM
    have h_bound : |(c : ℝ)| * (n:ℝ)^(-k₀) ≤ C * (n:ℝ)^(-(k₀+1)) := by
      convert hn' using 1 ; rw [ hn hnM ] ; norm_num [ abs_mul, abs_of_nonneg, hn''.le ];
    convert mul_le_mul_of_nonneg_right h_bound ( show ( 0 : ℝ ) ≤ n ^ ( k₀ + 1 ) by positivity ) using 1 <;> ring;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; norm_num;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring_nf ; norm_num;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ) ≤ C$ leads to a contradiction.
  have h_contradiction : ∃ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ ∧ |(c : ℝ)| * (n:ℝ) > C := by
    have h_contradiction : ∃ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ := by
      convert ZHat.frequently_ofNat_proj r₀ M using 1;
    rw [ Filter.frequently_atTop ] at *;
    exact fun n => by rcases h_contradiction ( n + ⌈C / |(c : ℝ)|⌉₊ + 1 ) with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, by linarith, hm₂, by nlinarith [ Nat.le_ceil ( C / |(c : ℝ)| ), show ( m : ℝ ) ≥ n + ⌈C / |(c : ℝ)|⌉₊ + 1 by exact_mod_cast hm₁, abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ), mul_div_cancel₀ C ( ne_of_gt ( abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ) ) ) ] ⟩ ;
  exact h_contradiction <| by filter_upwards [ h_bound ] with n hn hn' using by linarith [ hn hn'.1 ] ;

/-- **Uniqueness of the governing family.**  Two continuous families that govern the same
sequence are equal.  This uses density of `ℕ` in `Ẑ` and the continuity of coefficient
extraction. -/
theorem GovC.unique {F G : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G a) : F = G := by
  have hH : ∀ N : ℤ, BigOpow (fun n => pval ((F - G) (ZHat.ofNat n)) N n) (-(N + 1)) := by
    intro N
    obtain ⟨C₁, hC₁⟩ := hf N
    obtain ⟨C₂, hC₂⟩ := hg N
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with n hn₁ hn₂
    have hpv : pval ((F - G) (ZHat.ofNat n)) N n
        = pval (F (ZHat.ofNat n)) N n - pval (G (ZHat.ofNat n)) N n := by
      rw [ContinuousMap.sub_apply,
        show F (ZHat.ofNat n) - G (ZHat.ofNat n) = F (ZHat.ofNat n) + (- G (ZHat.ofNat n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv]
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]
  have hz : F - G = 0 := eq_zero_of_govNull (F - G) hH
  rw [← sub_eq_zero]; exact hz

/-! ## Realizability -/

/-
**Pointwise Borel bound** (the pointwise content of `governs_borelSeq`, with the
completeness threshold taken as a hypothesis and the constant exposed).
-/
theorem borelSeq_sub_pval_le (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hcomplete : ∀ k : ℤ, f.order ≤ k → k ≤ N → (|(f.coeff k : ℝ)| + 1) * 2 ^ k.toNat ≤ (n : ℝ)) :
    |borelSeq f n - pval f N n|
      ≤ ((∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)|) + 2) * (n : ℝ) ^ (-(N + 1)) := by
  -- By definition of `borelSeq` and `pval`, we can split the difference into two sums.
  have h_split : borelSeq f n - pval f N n = ∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    rw [ borelSeq, pval_eq_finset_sum f N n ];
    rw [ ← Finset.sum_sdiff ( show Finset.Icc ( f.order ) N ⊆ Finset.filter ( fun k => ( |( f.coeff k : ℝ )| + 1 ) * 2 ^ k.toNat ≤ n ) ( Finset.Icc ( f.order ) n ) from fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ by linarith [ Finset.mem_Icc.mp hx ], by linarith [ Finset.mem_Icc.mp hx, show ( n : ℤ ) ≥ N by
                                                                                                                                                                                                                                                                                                              contrapose! hcomplete;
                                                                                                                                                                                                                                                                                                              use N;
                                                                                                                                                                                                                                                                                                              refine' ⟨ _, le_rfl, _ ⟩;
                                                                                                                                                                                                                                                                                                              · linarith [ Finset.mem_Icc.mp hx ];
                                                                                                                                                                                                                                                                                                              · refine' lt_of_lt_of_le _ ( le_mul_of_one_le_left ( by positivity ) _ );
                                                                                                                                                                                                                                                                                                                · norm_cast at *;
                                                                                                                                                                                                                                                                                                                  exact lt_of_lt_of_le ( show n < 2 ^ n from Nat.recOn n ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ Nat.one_le_pow n 2 zero_lt_two ] ) ( pow_le_pow_right₀ ( by norm_num ) ( by linarith [ Int.self_le_toNat N ] ) );
                                                                                                                                                                                                                                                                                                                · exact le_add_of_nonneg_left ( abs_nonneg _ ) ] ⟩, hcomplete x ( by linarith [ Finset.mem_Icc.mp hx ] ) ( by linarith [ Finset.mem_Icc.mp hx ] ) ⟩ ) ] ; aesop;
  -- Bound the absolute value of the remaining sum.
  have h_bound : |∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)| + ∑ k ∈ Finset.Ioc (max N 0 + 1) n, (2 : ℝ) ^ (-k)) * (n : ℝ) ^ (-(N + 1)) := by
    have h_bound : ∀ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, |(f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else (2 : ℝ) ^ (-k)) * (n : ℝ) ^ (-(N + 1)) := by
      intro k hk; split_ifs <;> simp_all +decide [ abs_mul, abs_of_nonneg, zpow_nonneg ] ;
      · gcongr;
        rw [ ← zpow_neg ] ; exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ hk.2 ( by linarith ) ] ) ;
      · -- Since $k > \max N 0 + 1$, we have $k \geq 1$.
        have hk_pos : 1 ≤ k := by
          linarith [ le_max_right N 0 ];
        -- Since $k > \max N 0 + 1$, we have $|(f.coeff k : ℝ)| \leq n * 2^{-k}$.
        have h_coeff_bound : |(f.coeff k : ℝ)| ≤ (n : ℝ) * (2 : ℝ) ^ (-k) := by
          rcases k with ( _ | k ) <;> norm_num [ zpow_neg, zpow_ofNat ] at *;
          · rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> first | positivity | nlinarith [ pow_pos ( zero_lt_two' ℝ ) ‹_› ] ;
          · tauto;
        refine le_trans ( mul_le_mul_of_nonneg_right h_coeff_bound <| by positivity ) ?_;
        group;
        rw [ mul_assoc, mul_comm ];
        rw [ mul_assoc, ← zpow_add_one₀ ( by positivity ) ] ; ring_nf;
        exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast ) ( by omega ) ) ( by positivity );
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum h_bound ) _ );
    rw [ ← Finset.sum_mul _ _ _ ];
    rw [ Finset.sum_ite ];
    gcongr; all_goals grind;
  refine h_split ▸ h_bound.trans ?_;
  gcongr;
  convert zpow_two_neg_sum_le _ _ using 1;
  exact fun k hk => by linarith [ Finset.mem_Ioc.mp hk, le_max_right N 0 ] ;

/-
**Uniform Borel diagonal bound.**  The Borel diagonal `n ↦ borelSeq (F (ofNat n)) n`
approximates the truncated Poincaré sums to order `N` with a uniform `O(n^{-(N+1)})`
error.
-/
theorem borel_diag_bigOpow (F : C(ZHat, ℚ⸨X⸩)) (N : ℤ) :
    BigOpow (fun n => borelSeq (F (ZHat.ofNat n)) n - pval (F (ZHat.ofNat n)) N n) (-(N + 1)) := by
  by_contra h;
  exact h <| by
    let ⟨L, hL⟩ := QPCF.order_uniform_bound F
    let ⟨B, hB0, hB⟩ := QPCF.coeff_uniform_bound_range F L (max N 0 + 1)
    have hBall : ∀ n : ℕ, ∀ k : ℤ, k ≤ max N 0 + 1 → |((F (ZHat.ofNat n)).coeff k : ℝ)| ≤ B := by
      exact fun n k hk => if hk' : k < L then by simp +decide [ hL _ _ hk' ] ; linarith else hB _ _ ( le_of_not_gt hk' ) hk
    refine' ⟨ ( Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ) ).card * B + 2, Filter.eventually_atTop.mpr ⟨ ⌈ ( B + 1 ) * 2 ^ ( Max.max N 0 |> Int.toNat ) ⌉₊ + 1, fun n hn => _ ⟩ ⟩;
    refine' le_trans ( borelSeq_sub_pval_le ( F ( ZHat.ofNat n ) ) N n ( by linarith ) _ ) _;
    · intro k hk₁ hk₂; refine' le_trans _ ( Nat.le_of_ceil_le ( by linarith : ⌈ ( B + 1 ) * 2 ^ ( max N 0 |> Int.toNat ) ⌉₊ ≤ n ) ) ;
      gcongr;
      · exact hBall n k ( by linarith [ le_max_left N 0, le_max_right N 0 ] );
      · norm_num;
      · grind;
    · gcongr;
      exact le_trans ( Finset.sum_le_sum fun x hx => hBall n x <| Finset.mem_Icc.mp hx |>.2 ) <| by norm_num;

/-- **Realizability (Lemma 6.5).**  Every continuous family governs some real sequence,
namely the Borel diagonal `n ↦ borelSeq (F (ofNat n)) n`. -/
theorem GovC.exists (F : C(ZHat, ℚ⸨X⸩)) : ∃ a : ℕ → ℝ, GovC F a :=
  ⟨fun n => borelSeq (F (ZHat.ofNat n)) n, fun N => borel_diag_bigOpow F N⟩

/-! ## Compatibility with `∼` -/

theorem GovC.congr {F : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC F a) (hab : AsymEquiv a b) : GovC F b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - a n)) (-(N + 1)) :=
    BigOpow.add (ha N) (negligible_iff_bigOpow.mp (AsymEquiv.symm hab) _)
  have : (fun n => b n - pval (F (ZHat.ofNat n)) N n)
      = fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - a n) := by
    funext n; ring
  rw [this]; exact h_sum

theorem GovC.asymEquiv_of_eq {F : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC F a) (hb : GovC F b) : AsymEquiv a b := by
  rw [AsymEquiv, negligible_iff_bigOpow]
  intro k
  obtain ⟨C₁, hC₁⟩ := ha (k - 1)
  obtain ⟨C₂, hC₂⟩ := hb (k - 1)
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with n hn₁ hn₂
  have hk : (-(k - 1 + 1) : ℤ) = -k := by ring
  rw [hk] at hn₁ hn₂
  rw [abs_le] at hn₁ hn₂
  rw [abs_le, add_mul]
  constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]

/-! ## The isomorphism -/

/-- **The general sequence space `S`.**  Real sequences governed by *some* continuous
family over `Ẑ` form a subring of `(ℕ → ℝ)`. -/
noncomputable def govGenSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ F : C(ZHat, ℚ⸨X⸩), GovC F a}
  zero_mem' := ⟨0, GovC.zero⟩
  one_mem' := ⟨1, GovC.one⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovC.add hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovC.mul hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovC.neg hF⟩

/-- The continuous family governing a member of `S` (chosen; unique by `GovC.unique`). -/
noncomputable def govGenFamily (x : govGenSubring) : C(ZHat, ℚ⸨X⸩) :=
  Classical.choose x.2

theorem govGenFamily_spec (x : govGenSubring) : GovC (govGenFamily x) x.1 :=
  Classical.choose_spec x.2

theorem govGenFamily_eq_iff {x : govGenSubring} {F : C(ZHat, ℚ⸨X⸩)} :
    govGenFamily x = F ↔ GovC F x.1 := by
  constructor
  · rintro rfl; exact govGenFamily_spec x
  · intro h; exact GovC.unique (govGenFamily_spec x) h

/-- **The governing-family map `Φ` (Definition 3.8, general case).** -/
noncomputable def govGenPhi : govGenSubring →+* C(ZHat, ℚ⸨X⸩) where
  toFun := govGenFamily
  map_one' := govGenFamily_eq_iff.mpr GovC.one
  map_zero' := govGenFamily_eq_iff.mpr GovC.zero
  map_add' x y :=
    govGenFamily_eq_iff.mpr (GovC.add (govGenFamily_spec x) (govGenFamily_spec y))
  map_mul' x y :=
    govGenFamily_eq_iff.mpr (GovC.mul (govGenFamily_spec x) (govGenFamily_spec y))

@[simp] theorem govGenPhi_apply (x : govGenSubring) : govGenPhi x = govGenFamily x := rfl

/-- **Realizability / surjectivity (Lemma 6.5).** -/
theorem govGenPhi_surjective : Function.Surjective govGenPhi := by
  intro F
  obtain ⟨a, ha⟩ := GovC.exists F
  exact ⟨⟨a, ⟨F, ha⟩⟩, govGenFamily_eq_iff.mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govGenPhi_eq_iff_asymEquiv (x y : govGenSubring) :
    govGenPhi x = govGenPhi y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govGenPhi_apply] at h
    have hx := govGenFamily_spec x
    have hy := govGenFamily_spec y
    rw [h] at hx
    exact GovC.asymEquiv_of_eq hx hy
  · intro h
    simp only [govGenPhi_apply]
    have hx := govGenFamily_spec x
    have hxy : GovC (govGenFamily x) y.1 := GovC.congr hx h
    exact GovC.unique hxy (govGenFamily_spec y)

/-- **The general governing isomorphism (fully general form of Theorems 4.4 / 1.3).**
The ring `S/∼` is isomorphic to `C(Ẑ, Q((t)))`. -/
noncomputable def governingGenIso :
    (govGenSubring ⧸ RingHom.ker govGenPhi) ≃+* C(ZHat, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective govGenPhi_surjective

end QPCF