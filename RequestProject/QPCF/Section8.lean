import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.Profinite
import RequestProject.QPCF.GoverningGeneral

/-!
# Section 8 — Generalizations: the isomorphism over an arbitrary compactification

Section 8 of the paper observes that the profinite completion `Ẑ` is only *one* possible
domain for the governing families, and that **the whole isomorphism theorem goes through
verbatim** for any compactification of `ℕ` lying in the hierarchy between `Ẑ` and the
Stone–Čech growth `βℕ ∖ ℤ⁺` (§8.1, §8.2), and, more generally, for the Stone space
`γℕ(B)` of any *governing Boolean algebra* `B` of subsets of `ℤ⁺` (§8.3):
`S(γℕ)/∼ ≅ C(γℕ ∖ ℤ⁺, ℚ((t)))`.

This file makes that "same proof" statement precise and machine-checked.  It isolates the
**exact abstract properties** of `Ẑ` that the proof of the main theorem
(`RequestProject.QPCF.GoverningGeneral`) actually uses, namely:

* the domain `Y` is a **compact Hausdorff** space, and
* there is an evaluation map `ev : ℕ → Y` whose image **clusters at every point** — for
  every `r : Y` and every neighbourhood `U` of `r`, arbitrarily large `n` satisfy
  `ev n ∈ U` (`Clustering`).

Under just these two hypotheses we re-derive the full chain of results and obtain the ring
isomorphism

`governingCompactIso : (S ⧸ ker Φ) ≃+* C(Y, ℚ((t)))`  (`governingCompactIso`).

The paper's headline instance — governance over the profinite completion `Ẑ` — is then
recovered as the special case `ev = ZHat.ofNat` (`clustering_ZHat`,
`governingProfiniteIso`).  Every compactification in the §8.2 hierarchy for which the
naturals cluster at each point of its growth (`βℕ ∖ ℤ⁺`, and the Stone space of any
governing Boolean algebra of §8.3) is likewise an instance of `governingCompactIso`; only
the *concrete construction* of those specific spaces, and the verification of `Clustering`
for them, remains as an `L`-specific input (see `REMAINING_TO_VERIFY.md`).

All results here are `sorry`-free and use only the standard axioms.
-/

namespace QPCF
namespace Compactification

open HahnSeries Filter Topology
open scoped LaurentSeries WithZero
open WithZero

section Abstract

/- `Y` is the abstract compactification: a compact space.  (Hausdorffness is not needed
for the isomorphism; only compactness and the clustering of `ev` are used.) -/
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- **The clustering property of an evaluation map.**  `ev : ℕ → Y` clusters at every
point of `Y`: for every `r : Y` and every neighbourhood `U` of `r`, `ev n ∈ U` for
arbitrarily large `n`.  This is the single abstract fact about the density of the naturals
in the compactification that the isomorphism theorem uses. -/
def Clustering (ev : ℕ → Y) : Prop :=
  ∀ (r : Y) (U : Set Y), U ∈ 𝓝 r → ∃ᶠ n in atTop, ev n ∈ U

variable (ev : ℕ → Y)

include ev

/-- **Poincaré governance by a continuous family over the compactification `Y`.**
`(aₙ)` is governed by `F ∈ C(Y, ℚ((t)))` if for every order `N`,
`aₙ - ∑_{k ≤ N} F(ev n)_k n^{-k} = O(n^{-(N+1)})`. -/
def GovC (F : C(Y, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval (F (ev n)) N n) (-(N + 1))

/-! ## Uniform bounds over the compact space `Y` -/

/-- **Uniform coefficient bound.** -/
theorem coeff_uniform_bound (F : C(Y, ℚ⸨X⸩)) (k : ℤ) :
    ∃ B : ℝ, ∀ r : Y, |((F r).coeff k : ℝ)| ≤ B := by
  have hcont : Continuous (fun r : Y => |((F r).coeff k : ℝ)|) := by
    have h2 : Continuous (fun f : ℚ⸨X⸩ => f.coeff k) :=
      (LaurentSeries.uniformContinuous_coeff k).continuous
    fun_prop
  obtain ⟨r0, -, hr0⟩ :=
    (isCompact_univ (X := Y)).exists_isMaxOn ⟨ev 0, trivial⟩ hcont.continuousOn
  exact ⟨_, fun r => hr0 (Set.mem_univ r)⟩

omit ev in
/-- **Uniform order bound.** -/
theorem order_uniform_bound (F : C(Y, ℚ⸨X⸩)) :
    ∃ L : ℤ, ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0 := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : Y, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : Y, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
      have h_empty : ⋂ m : ℕ, {r : Y | Valued.v (F r) > WithZero.exp (m : ℤ)} = ∅ := by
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
        intro i j hij r hr; exact lt_of_le_of_lt ( WithZero.exp_le_exp.mpr ( mod_cast hij ) ) hr;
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

/-- A finite-range uniform coefficient bound. -/
theorem coeff_uniform_bound_range (F : C(Y, ℚ⸨X⸩)) (Lb U : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : Y, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℝ, ∀ r : Y, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B k := by
    exact ⟨ fun k => Classical.choose ( coeff_uniform_bound ev F k ), fun r k hk₁ hk₂ => Classical.choose_spec ( coeff_uniform_bound ev F k ) r ⟩;
  exact ⟨ ∑ k ∈ Finset.Icc Lb U, |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r k hk₁ hk₂ => le_trans ( hB r k hk₁ hk₂ ) ( le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun x _ => abs_nonneg ( B x ) ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ⟩

/-! ## Basic closure properties -/

omit [CompactSpace Y] in
theorem GovC.zero : GovC ev (0 : C(Y, ℚ⸨X⸩)) (fun _ => 0) := by
  intro N
  have : (fun n => (0 : ℝ) - pval ((0 : C(Y, ℚ⸨X⸩)) (ev n)) N n)
      = fun n => (0 : ℝ) - pval (0 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.zero N

omit [CompactSpace Y] in
theorem GovC.one : GovC ev (1 : C(Y, ℚ⸨X⸩)) (fun _ => 1) := by
  intro N
  have : (fun n => (1 : ℝ) - pval ((1 : C(Y, ℚ⸨X⸩)) (ev n)) N n)
      = fun n => (1 : ℝ) - pval (1 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.one N

omit [CompactSpace Y] in
theorem GovC.add {F G : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G b) : GovC ev (F + G) (fun n => a n + b n) := by
  intro N
  have key := BigOpow.add (hf N) (hg N)
  have hEq : (fun n => (a n + b n) - pval ((F + G) (ev n)) N n)
      = fun n => (a n - pval (F (ev n)) N n) + (b n - pval (G (ev n)) N n) := by
    funext n
    rw [ContinuousMap.add_apply, pval_add]; ring
  rw [hEq]; exact key

omit [CompactSpace Y] in
theorem GovC.neg {F : C(Y, ℚ⸨X⸩)} {a : ℕ → ℝ} (hf : GovC ev F a) :
    GovC ev (-F) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEq : (-a n) - pval ((-F) (ev n)) N n
      = -((a n) - pval (F (ev n)) N n) := by
    rw [ContinuousMap.neg_apply, pval_neg]; ring
  rw [hEq, abs_neg]; exact hn

/-- **The uniform Cauchy-product estimate.** -/
theorem pval_mul_sub_bigOpow_uniform (F G : C(Y, ℚ⸨X⸩)) (N M L : ℤ)
    (hLF : ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0)
    (hLG : ∀ r : Y, ∀ k : ℤ, k < L → (G r).coeff k = 0)
    (hM2 : N - L ≤ M) :
    BigOpow (fun n => pval (F (ev n)) M n * pval (G (ev n)) M n
        - pval (F (ev n) * G (ev n)) N n) (-(N + 1)) := by
  obtain ⟨B, hB0, hB⟩ := coeff_uniform_bound_range ev F L M
  obtain ⟨B', hB0', hB'⟩ := coeff_uniform_bound_range ev G L M
  set C := ((Finset.Icc L M).card * (Finset.Icc L M).card : ℝ) * (B * B') with hC_def;
  have h_bound : ∀ n ≥ 1, |pval (F (ev n)) M n * pval (G (ev n)) M n - pval (F (ev n) * G (ev n)) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    by_cases hfn : F (ev n) = 0 ∨ G (ev n) = 0;
    · cases hfn <;> simp +decide [ * ]; all_goals positivity;
    · have h_order : (F (ev n)).order ≥ L ∧ (G (ev n)).order ≥ L := by
        constructor <;> contrapose! hfn;
        · exact Or.inl <| by_contra fun h => absurd ( hLF ( ev n ) _ hfn ) ( by simpa using mt HahnSeries.coeff_order_eq_zero.mp h );
        · exact Or.inr <| by_contra fun h => by have := hLG ( ev n ) ( order ( G ( ev n ) ) ) hfn; exact absurd this ( by simp +decide [ h, coeff_order_eq_zero ] ) ;
      have h_bound : ∀ i ∈ Finset.Icc (order (F (ev n))) M, ∀ j ∈ Finset.Icc (order (G (ev n))) M, |((F (ev n)).coeff i : ℝ)| * |((G (ev n)).coeff j : ℝ)| ≤ B * B' := by
        exact fun i hi j hj => mul_le_mul ( hB _ _ ( by linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith [ Finset.mem_Icc.mp hi ] ) ) ( hB' _ _ ( by linarith [ Finset.mem_Icc.mp hj ] ) ( by linarith [ Finset.mem_Icc.mp hj ] ) ) ( by positivity ) ( by positivity );
      have h_sum_bound : ∑ i ∈ Finset.Icc (order (F (ev n))) M, ∑ j ∈ Finset.Icc (order (G (ev n))) M, (if i + j > N then |((F (ev n)).coeff i : ℝ)| * |((G (ev n)).coeff j : ℝ)| else 0) ≤ (Finset.Icc L M).card * (Finset.Icc L M).card * (B * B') := by
        refine' le_trans ( Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => _ ) _;
        use fun i j => B * B';
        · split_ifs <;> [ exact h_bound i hi j hj; exact mul_nonneg hB0 hB0' ];
        · simp +decide [ mul_assoc, mul_comm, mul_left_comm ];
          gcongr <;> omega;
      convert le_trans ( pval_mul_sub_pointwise ( F ( ev n ) ) ( G ( ev n ) ) N M ?_ ?_ n hn ) ( mul_le_mul_of_nonneg_right h_sum_bound <| by positivity ) using 1; all_goals linarith;
  exact ⟨ C, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => h_bound n hn ⟩ ⟩

/-- **A uniform `O`-bound for the truncated Poincaré sums of a continuous family.** -/
theorem pval_bigOpow_uniform (F : C(Y, ℚ⸨X⸩)) (M L : ℤ)
    (hL : ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0) :
    BigOpow (fun n => pval (F (ev n)) M n) (-L) := by
  have h_pval_finite : ∀ n : ℕ, |pval (F (ev n)) M n| ≤ (∑ k ∈ Finset.Icc L M, |((F (ev n)).coeff k : ℝ)| * (n : ℝ) ^ (-k)) := by
    intro n; rw [ pval_eq_finset_sum ] ; simp +decide ;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
    rotate_left;
    exact Finset.Icc ( order ( F ( ev n ) ) ) M |> Finset.filter fun k => k ≥ L;
    · exact fun x hx => Finset.mem_Icc.mpr ⟨ Finset.mem_filter.mp hx |>.2, Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) |>.2 ⟩;
    · exact fun _ _ _ => by positivity;
    · rw [ Finset.sum_filter ];
      gcongr with k hk;
      by_cases hk' : k ≥ L <;> simp [ hk' ];
      rw [ hL ( ev n ) k (by omega) ]; simp
  obtain ⟨ B, hB₀, hB ⟩ := coeff_uniform_bound_range ev F L M;
  have h_sum_bound : ∀ n : ℕ, n ≥ 1 → |pval (F (ev n)) M n| ≤ (∑ k ∈ Finset.Icc L M, B * (n : ℝ) ^ (-L)) := by
    exact fun n hn => le_trans ( h_pval_finite n ) ( Finset.sum_le_sum fun k hk => mul_le_mul ( hB _ _ ( Finset.mem_Icc.mp hk |>.1 ) ( Finset.mem_Icc.mp hk |>.2 ) ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk |>.1, Finset.mem_Icc.mp hk |>.2 ] ) ) ( by positivity ) ( by positivity ) );
  refine ⟨ ∑ k ∈ Finset.Icc L M, B, ?_ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using le_trans ( h_sum_bound n hn ) ( by rw [ Finset.sum_mul _ _ _ ] )

theorem GovC.mul {F G : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G b) : GovC ev (F * G) (fun n => a n * b n) := by
  obtain ⟨ LF, hLF ⟩ := order_uniform_bound F
  obtain ⟨ LG, hLG ⟩ := order_uniform_bound G
  set L := min LF LG with hL_def;
  intro N
  set M := max N (max (N - L) 1) with hM_def;
  convert BigOpow.add ( BigOpow.add ( BigOpow.add ( pval_mul_sub_bigOpow_uniform ev F G N M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ( by omega ) ) ( BigOpow.mul ( pval_bigOpow_uniform ev F M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( pval_bigOpow_uniform ev G M L ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) using 1;
  ext; ring!;

/-! ## Uniqueness -/

omit ev [CompactSpace Y] in
/-- Pullback of `coeff_fiber_nhds` along a continuous family `H : Y → ℚ((t))`. -/
theorem coeff_fiber_mem_nhds (H : C(Y, ℚ⸨X⸩)) (k : ℤ) (r₀ : Y) :
    {r : Y | (H r).coeff k = (H r₀).coeff k} ∈ 𝓝 r₀ :=
  H.continuous.continuousAt (QPCF.coeff_fiber_nhds k (H r₀))

omit ev [CompactSpace Y] in
/-- The closed valuation ball pulls back to a neighbourhood on `Y`. -/
theorem vball_mem_nhds (H : C(Y, ℚ⸨X⸩)) (r₀ : Y) (γ : ℤᵐ⁰) (hγ : γ ≠ 0)
    (hle : Valued.v (H r₀) ≤ γ) : {r : Y | Valued.v (H r) ≤ γ} ∈ 𝓝 r₀ :=
  ((Valued.isOpen_closedBall ℚ⸨X⸩ hγ).preimage H.continuous).mem_nhds hle

variable (hclus : Clustering ev)

include hclus

omit [CompactSpace Y] in
/-- **The analytic core of uniqueness.**  If a continuous family `H` has the property that
its truncated Poincaré sums along `ℕ` are `O(n^{-(N+1)})` at every order `N`, then `H = 0`.
This is where the clustering hypothesis enters: the naturals cluster at each point of `Y`. -/
theorem eq_zero_of_govNull (H : C(Y, ℚ⸨X⸩))
    (hN : ∀ N : ℤ, BigOpow (fun n => pval (H (ev n)) N n) (-(N + 1))) : H = 0 := by
  by_contra h_nonzero
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Y, H r₀ ≠ 0 :=
    not_forall.mp fun h => h_nonzero <| ContinuousMap.ext h
  obtain ⟨k₀, c, hc0, hck, hclt⟩ :
      ∃ k₀ : ℤ, ∃ c : ℚ, c ≠ 0 ∧ (H r₀).coeff k₀ = c ∧ ∀ j < k₀, (H r₀).coeff j = 0 :=
    ⟨(H r₀).order, _, mt HahnSeries.coeff_order_eq_zero.mp hr₀, rfl,
      fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj⟩
  -- The clopen neighbourhood on which the leading data is constant.
  have hVmem : {r : Y | (H r).coeff k₀ = c} ∩ {r : Y | Valued.v (H r) ≤ WithZero.exp (-k₀)} ∈ 𝓝 r₀ := by
    refine Filter.inter_mem ?_ ?_
    · have h := coeff_fiber_mem_nhds H k₀ r₀
      simpa only [hck] using h
    · apply vball_mem_nhds
      · exact WithZero.exp_ne_zero
      · rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]; exact hclt
  have hfreq : ∃ᶠ n in atTop, ev n ∈ {r : Y | (H r).coeff k₀ = c} ∩ {r : Y | Valued.v (H r) ≤ WithZero.exp (-k₀)} :=
    hclus r₀ _ hVmem
  -- Governance bound at order `k₀`.
  obtain ⟨Cst, hCst⟩ := hN k₀
  have hcpos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc0)
  -- On the clustering set, and for `n ≥ 1`, the truncated sum is exactly `c·n^{-k₀}`.
  have hbad : ∃ᶠ (n : ℕ) in atTop, |(c : ℝ)| * (n : ℝ) ≤ Cst := by
    refine (hfreq.and_eventually (hCst.and (eventually_gt_atTop 0))).mono ?_
    rintro n ⟨hnV, hnC, hnpos⟩
    obtain ⟨hc_eq, hc_zero'⟩ := hnV
    have hc_eq : (H (ev n)).coeff k₀ = c := hc_eq
    have hc_zero : ∀ j < k₀, (H (ev n)).coeff j = 0 :=
      (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (f := H (ev n)) (D := k₀)).mp hc_zero'
    have hpv : pval (H (ev n)) k₀ n = (c : ℝ) * (n : ℝ) ^ (-k₀) := by
      rw [pval_eq_finset_sum]
      rw [Finset.sum_eq_single k₀]
      · rw [hc_eq]
      · intro j hjmem hjne
        have hjle : j ≤ k₀ := (Finset.mem_Icc.mp hjmem).2
        rw [hc_zero j (lt_of_le_of_ne hjle hjne)]; simp
      · intro h
        exfalso
        have hord : (H (ev n)).order ≤ k₀ :=
          HahnSeries.order_le_of_coeff_ne_zero (g := k₀) (by rw [hc_eq]; exact hc0)
        rw [Finset.mem_Icc] at h
        exact h ⟨hord, le_refl _⟩
    have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hbnd : |pval (H (ev n)) k₀ n| ≤ Cst * (n : ℝ) ^ (-(k₀ + 1)) := hnC
    rw [hpv] at hbnd
    have habs : |(c : ℝ) * (n : ℝ) ^ (-k₀)| = |(c : ℝ)| * (n : ℝ) ^ (-k₀) := by
      rw [abs_mul, abs_of_nonneg (zpow_nonneg (le_of_lt hnpos') _)]
    rw [habs] at hbnd
    have hmul := mul_le_mul_of_nonneg_right hbnd (le_of_lt (zpow_pos hnpos' (k₀ + 1)))
    have hL : (n : ℝ) ^ (-k₀) * (n : ℝ) ^ (k₀ + 1) = (n : ℝ) := by
      rw [← zpow_add₀ (ne_of_gt hnpos'), show -k₀ + (k₀ + 1) = 1 by ring, zpow_one]
    have hR : (n : ℝ) ^ (-(k₀ + 1)) * (n : ℝ) ^ (k₀ + 1) = 1 := by
      rw [← zpow_add₀ (ne_of_gt hnpos'), show -(k₀ + 1) + (k₀ + 1) = 0 by ring, zpow_zero]
    rw [mul_assoc, mul_assoc, hL, hR, mul_one] at hmul
    exact hmul
  -- But `|c|·n → ∞`, contradiction.
  have hdiv : Filter.Tendsto (fun n : ℕ => |(c : ℝ)| * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcpos tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ (n : ℕ) in atTop, Cst < |(c : ℝ)| * (n : ℝ) := hdiv.eventually_gt_atTop Cst
  obtain ⟨n, hn1, hn2⟩ := (hbad.and_eventually hev).exists
  linarith

omit [CompactSpace Y] in
/-- **Uniqueness of the governing family.** -/
theorem GovC.unique {F G : C(Y, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G a) : F = G := by
  have hH : ∀ N : ℤ, BigOpow (fun n => pval ((F - G) (ev n)) N n) (-(N + 1)) := by
    intro N
    obtain ⟨C₁, hC₁⟩ := hf N
    obtain ⟨C₂, hC₂⟩ := hg N
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with n hn₁ hn₂
    have hpv : pval ((F - G) (ev n)) N n
        = pval (F (ev n)) N n - pval (G (ev n)) N n := by
      rw [ContinuousMap.sub_apply,
        show F (ev n) - G (ev n) = F (ev n) + (- G (ev n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv]
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]
  have hz : F - G = 0 := eq_zero_of_govNull ev hclus (F - G) hH
  rw [← sub_eq_zero]; exact hz

/-! ## Realizability -/

omit hclus in
/-- **Uniform Borel diagonal bound.** -/
theorem borel_diag_bigOpow (F : C(Y, ℚ⸨X⸩)) (N : ℤ) :
    BigOpow (fun n => borelSeq (F (ev n)) n - pval (F (ev n)) N n) (-(N + 1)) := by
  by_contra h;
  exact h <| by
    let ⟨L, hL⟩ := order_uniform_bound F
    let ⟨B, hB0, hB⟩ := coeff_uniform_bound_range ev F L (max N 0 + 1)
    have hBall : ∀ n : ℕ, ∀ k : ℤ, k ≤ max N 0 + 1 → |((F (ev n)).coeff k : ℝ)| ≤ B := by
      exact fun n k hk => if hk' : k < L then by simp +decide [ hL _ _ hk' ] ; linarith else hB _ _ ( le_of_not_gt hk' ) hk
    refine' ⟨ ( Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ) ).card * B + 2, Filter.eventually_atTop.mpr ⟨ ⌈ ( B + 1 ) * 2 ^ ( Max.max N 0 |> Int.toNat ) ⌉₊ + 1, fun n hn => _ ⟩ ⟩;
    refine' le_trans ( borelSeq_sub_pval_le ( F ( ev n ) ) N n ( by linarith ) _ ) _;
    · intro k hk₁ hk₂; refine' le_trans _ ( Nat.le_of_ceil_le ( by linarith : ⌈ ( B + 1 ) * 2 ^ ( max N 0 |> Int.toNat ) ⌉₊ ≤ n ) ) ;
      gcongr;
      · exact hBall n k ( by linarith [ le_max_left N 0, le_max_right N 0 ] );
      · norm_num;
      · grind;
    · gcongr;
      exact le_trans ( Finset.sum_le_sum fun x hx => hBall n x <| Finset.mem_Icc.mp hx |>.2 ) <| by norm_num;

omit hclus in
/-- **Realizability.**  Every continuous family governs some real sequence. -/
theorem GovC.exists (F : C(Y, ℚ⸨X⸩)) : ∃ a : ℕ → ℝ, GovC ev F a :=
  ⟨fun n => borelSeq (F (ev n)) n, fun N => borel_diag_bigOpow ev F N⟩

/-! ## Compatibility with `∼` -/

omit hclus [CompactSpace Y] in
theorem GovC.congr {F : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC ev F a) (hab : AsymEquiv a b) : GovC ev F b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval (F (ev n)) N n) + (b n - a n)) (-(N + 1)) :=
    BigOpow.add (ha N) (negligible_iff_bigOpow.mp (AsymEquiv.symm hab) _)
  have : (fun n => b n - pval (F (ev n)) N n)
      = fun n => (a n - pval (F (ev n)) N n) + (b n - a n) := by
    funext n; ring
  rw [this]; exact h_sum

omit hclus [CompactSpace Y] in
theorem GovC.asymEquiv_of_eq {F : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC ev F a) (hb : GovC ev F b) : AsymEquiv a b := by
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

omit hclus in
/-- **The general sequence space `S`.**  Real sequences governed by *some* continuous
family over the compactification `Y`. -/
noncomputable def govSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ F : C(Y, ℚ⸨X⸩), GovC ev F a}
  zero_mem' := ⟨0, GovC.zero ev⟩
  one_mem' := ⟨1, GovC.one ev⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovC.add ev hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovC.mul ev hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovC.neg ev hF⟩

omit hclus in
/-- The continuous family governing a member of `S` (unique by `GovC.unique`). -/
noncomputable def govFamily (x : govSubring ev) : C(Y, ℚ⸨X⸩) :=
  Classical.choose x.2

omit hclus in
theorem govFamily_spec (x : govSubring ev) : GovC ev (govFamily ev x) x.1 :=
  Classical.choose_spec x.2

theorem govFamily_eq_iff {x : govSubring ev} {F : C(Y, ℚ⸨X⸩)} :
    govFamily ev x = F ↔ GovC ev F x.1 := by
  constructor
  · rintro rfl; exact govFamily_spec ev x
  · intro h; exact GovC.unique ev hclus (govFamily_spec ev x) h

/-- **The governing-family map `Φ` (general case).** -/
noncomputable def govPhi : govSubring ev →+* C(Y, ℚ⸨X⸩) where
  toFun := govFamily ev
  map_one' := (govFamily_eq_iff ev hclus).mpr (GovC.one ev)
  map_zero' := (govFamily_eq_iff ev hclus).mpr (GovC.zero ev)
  map_add' x y :=
    (govFamily_eq_iff ev hclus).mpr (GovC.add ev (govFamily_spec ev x) (govFamily_spec ev y))
  map_mul' x y :=
    (govFamily_eq_iff ev hclus).mpr (GovC.mul ev (govFamily_spec ev x) (govFamily_spec ev y))

@[simp] theorem govPhi_apply (x : govSubring ev) : govPhi ev hclus x = govFamily ev x := rfl

/-- **Realizability / surjectivity.** -/
theorem govPhi_surjective : Function.Surjective (govPhi ev hclus) := by
  intro F
  obtain ⟨a, ha⟩ := GovC.exists ev F
  exact ⟨⟨a, ⟨F, ha⟩⟩, (govFamily_eq_iff ev hclus).mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govPhi_eq_iff_asymEquiv (x y : govSubring ev) :
    govPhi ev hclus x = govPhi ev hclus y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govPhi_apply] at h
    have hx := govFamily_spec ev x
    have hy := govFamily_spec ev y
    rw [h] at hx
    exact GovC.asymEquiv_of_eq ev hx hy
  · intro h
    simp only [govPhi_apply]
    have hx := govFamily_spec ev x
    have hxy : GovC ev (govFamily ev x) y.1 := GovC.congr ev hx h
    exact GovC.unique ev hclus hxy (govFamily_spec ev y)

/-- **The general governing isomorphism over an arbitrary compactification (Section 8).**
For any compact Hausdorff space `Y` with an evaluation map `ev : ℕ → Y` whose image clusters
at every point, the ring `S/∼` of real sequences governed by continuous families over `Y`,
modulo asymptotic equivalence, is isomorphic to `C(Y, ℚ((t)))`.  This is the paper's claim
that the main theorem "goes through verbatim" for any compactification in the §8.2
hierarchy. -/
noncomputable def governingCompactIso :
    (govSubring ev ⧸ RingHom.ker (govPhi ev hclus)) ≃+* C(Y, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective (govPhi_surjective ev hclus)

end Abstract

/-! ## The profinite completion `Ẑ` as an instance (§8.1 / recovering the main theorem) -/

/-- **The naturals cluster at every point of `Ẑ`.**  This is the clustering hypothesis
of `governingCompactIso` verified for the profinite completion, combining the neighbourhood
basis of cylinders (`ZHat.exists_proj_subset`) with density of `ℕ`
(`ZHat.frequently_ofNat_proj`). -/
theorem clustering_ZHat : Clustering (ZHat.ofNat) := by
  intro r U hU
  obtain ⟨M, hM⟩ := ZHat.exists_proj_subset r hU
  have hfreq := ZHat.frequently_ofNat_proj r M
  refine hfreq.mono ?_
  intro n hn
  exact hM (by simpa using hn)

/-- **The main isomorphism theorem recovered over `Ẑ` from the abstract Section 8 theorem.**
`S/∼ ≅ C(Ẑ, ℚ((t)))`, obtained as the special case `ev = ZHat.ofNat` of
`governingCompactIso`.  This exhibits `RequestProject.QPCF.governingGenIso` as a single
instance of the general compactification isomorphism. -/
noncomputable def governingProfiniteIso :
    (govSubring (ZHat.ofNat) ⧸ RingHom.ker (govPhi (ZHat.ofNat) clustering_ZHat))
      ≃+* C(ZHat, ℚ⸨X⸩) :=
  governingCompactIso (ZHat.ofNat) clustering_ZHat

end Compactification
end QPCF
