import Beta.Kernel
import Beta.Forward
import Beta.Regressions
import Forward.Part3Final
import RequestProject.QPCF.Section8

/-!
# β₅: governance ring, realization, transport, and projection
-/

namespace QPCF.Beta

open Filter Topology Set
open scoped BigOperators LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Zero is governed by the zero family. -/
theorem GovBeta.zero : GovBeta (0 : C(Remainder, ℚ⸨X⸩)) (fun _ => 0) := by
  intro U N
  refine ⟨0, ?_⟩
  convert U.2 (Filter.eventually_cofinite_ne 0) using 1
  ext n
  simp [QPCF.pval, Nat.one_le_iff_ne_zero]

/-- One is governed by the constant-one family. -/
theorem GovBeta.one : GovBeta (1 : C(Remainder, ℚ⸨X⸩)) (fun _ => 1) := by
  intro U N
  obtain ⟨C, hC⟩ := QPCF.Governs.one N
  refine ⟨C, U.2 (Filter.mem_cofinite.mpr ?_)⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ |(1 : ℝ) - QPCF.pval (1 : ℚ⸨X⸩) N n| ≤
        C * (n : ℝ) ^ (-(N + 1)) := by
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
    exact ⟨hn1, hn⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact Set.finite_iff_bddAbove.mpr
    ⟨M, fun n hn => not_lt.mp fun h => hn (hM n h.le)⟩

/-
Governance is closed under negation.
-/
theorem GovBeta.neg {F : C(Remainder, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (ha : GovBeta F a) : GovBeta (-F) (fun n => -a n) := by
  intro U N;
  convert ha U N using 3;
  ext; simp [pval_neg];
  exact fun _ => by rw [ neg_add_eq_sub, abs_sub_comm ] ;

/-
Governance is closed under addition.
-/
theorem GovBeta.add {F G : C(Remainder, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovBeta F a) (hb : GovBeta G b) :
    GovBeta (F + G) (fun n => a n + b n) := by
  intro U N;
  obtain ⟨ C, hC ⟩ := ha U N;
  obtain ⟨ D, hD ⟩ := hb U N;
  refine' ⟨ C + D, Filter.mem_of_superset ( Filter.inter_mem hC hD ) _ ⟩;
  intro n hn; simp_all +decide [ add_mul, pval_add ] ;
  exact abs_le.mpr ⟨ by linarith [ abs_le.mp hn.1.2, abs_le.mp hn.2.2 ], by linarith [ abs_le.mp hn.1.2, abs_le.mp hn.2.2 ] ⟩

/-- A polynomial-order bound measured on a set belonging to `U`. -/
def UBigOpow (U : Remainder) (f : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧ |f n| ≤ C * (n : ℝ) ^ e} ∈ U.1

lemma UBigOpow.of_bigOpow (U : Remainder) {f : ℕ → ℝ} {e : ℤ}
    (h : QPCF.BigOpow f e) : UBigOpow U f e := by
  obtain ⟨ C, hC ⟩ := h;
  refine' ⟨ C, _ ⟩;
  obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp hC;
  refine' Filter.mem_of_superset _ _;
  exact { n | N + 1 ≤ n };
  · exact U.2 ( Filter.mem_cofinite.mpr <| Set.finite_iff_bddAbove.mpr ⟨ N, fun n hn => not_lt.mp fun contra => hn <| by simpa using by linarith ⟩ );
  · grind +qlia

lemma UBigOpow.add (U : Remainder) {f g : ℕ → ℝ} {e : ℤ}
    (hf : UBigOpow U f e) (hg : UBigOpow U g e) :
    UBigOpow U (fun n => f n + g n) e := by
  obtain ⟨ C, hC ⟩ := hf
  obtain ⟨ D, hD ⟩ := hg
  use C + D;
  refine' Filter.mem_of_superset ( Filter.inter_mem hC hD ) _;
  intro n hn; exact ⟨ hn.1.1, by rw [ add_mul ] ; exact abs_le.mpr ⟨ by linarith [ abs_le.mp hn.1.2, abs_le.mp hn.2.2 ], by linarith [ abs_le.mp hn.1.2, abs_le.mp hn.2.2 ] ⟩ ⟩ ;

lemma UBigOpow.mul (U : Remainder) {f g : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hf : UBigOpow U f e₁) (hg : UBigOpow U g e₂) :
    UBigOpow U (fun n => f n * g n) (e₁ + e₂) := by
  obtain ⟨ C₁, hC₁ ⟩ := hf
  obtain ⟨ C₂, hC₂ ⟩ := hg;
  exact ⟨ C₁ * C₂, Filter.inter_mem hC₁ hC₂ |> Filter.mem_of_superset <| fun n hn => ⟨ hn.1.1, by simpa [ mul_assoc, mul_left_comm, mul_add, zpow_add₀, show n ≠ 0 by linarith [ hn.1.1 ] ] using mul_le_mul ( hn.1.2 ) ( hn.2.2 ) ( by positivity ) ( by exact le_trans ( by positivity ) hn.1.2 ) ⟩ ⟩

lemma UBigOpow.mono (U : Remainder) {f : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hf : UBigOpow U f e₁) (h : e₁ ≤ e₂) : UBigOpow U f e₂ := by
  obtain ⟨ C, hC ⟩ := hf;
  refine' ⟨ Max.max C 0, _ ⟩;
  refine' Filter.mem_of_superset hC fun n hn => ⟨ hn.1, _ ⟩;
  exact le_trans hn.2 ( mul_le_mul ( le_max_left _ _ ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn.1 ) h ) ( by positivity ) ( by positivity ) )

lemma govAtU_iff_UBigOpow (U : Remainder) (f : ℚ⸨X⸩) (a : ℕ → ℝ) :
    GovAtU U f a ↔
      ∀ N : ℤ, UBigOpow U (fun n => a n - QPCF.pval f N n) (-(N + 1)) := by
  rfl

/-
Governance is closed under multiplication.
-/
theorem GovBeta.mul {F G : C(Remainder, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovBeta F a) (hb : GovBeta G b) :
    GovBeta (F * G) (fun n => a n * b n) := by
  intro U; specialize ha U; specialize hb U; simp_all +decide [ GovBeta ] ;
  intro N
  set f := F U
  set g := G U
  set L := min f.order g.order
  set M := max N (max (N - L) 1) with hM
  have hfg : UBigOpow U (fun n => (a n - pval f M n) * (b n - pval g M n)) (-(2 * M + 2)) := by
    convert UBigOpow.mul U ( govAtU_iff_UBigOpow U f a |>.1 ha M ) ( govAtU_iff_UBigOpow U g b |>.1 hb M ) using 1 ; ring
  have hfg' : UBigOpow U (fun n => (a n - pval f M n) * pval g M n) (-(M + 1 + g.order)) := by
    convert UBigOpow.mul U ( govAtU_iff_UBigOpow U f a |>.1 ha M ) ( UBigOpow.of_bigOpow U ( QPCF.pval_bigOpow g M ) ) using 1 ; ring!;
  have hfg'' : UBigOpow U (fun n => pval f M n * (b n - pval g M n)) (-(M + 1 + f.order)) := by
    have hfg'' : UBigOpow U (fun n => pval f M n) (-f.order) := by
      exact UBigOpow.of_bigOpow U ( QPCF.pval_bigOpow f M );
    convert UBigOpow.mul U hfg'' ( govAtU_iff_UBigOpow U g b |>.1 hb M ) using 1 ; ring
  have hfg''' : UBigOpow U (fun n => pval f M n * pval g M n - pval (f * g) N n) (-(N + 1)) := by
    apply UBigOpow.of_bigOpow;
    convert QPCF.pval_mul_sub_bigOpow f g N M _ _ using 1 <;> norm_num [ hM ]; all_goals grind
  have hfg'''' : UBigOpow U (fun n => a n * b n - pval (f * g) N n) (-(N + 1)) := by
    have hfg'''' : UBigOpow U (fun n => (a n - pval f M n) * (b n - pval g M n) + (a n - pval f M n) * pval g M n + pval f M n * (b n - pval g M n) + (pval f M n * pval g M n - pval (f * g) N n)) (-(N + 1)) := by
      have hfg'''' : UBigOpow U (fun n => (a n - pval f M n) * (b n - pval g M n)) (-(N + 1)) := by
        exact UBigOpow.mono U hfg ( by omega )
      have hfg''''' : UBigOpow U (fun n => (a n - pval f M n) * pval g M n) (-(N + 1)) := by
        apply UBigOpow.mono U hfg' (by
        grind)
      have hfg'''''' : UBigOpow U (fun n => pval f M n * (b n - pval g M n)) (-(N + 1)) := by
        apply UBigOpow.mono U hfg'' (by
        grind)
      exact UBigOpow.add U ( UBigOpow.add U ( UBigOpow.add U hfg'''' hfg''''' ) hfg'''''' ) hfg''';
    convert hfg'''' using 2 ; ring
  exact hfg''''

/-- The β-governed sequences form a subring. -/
noncomputable def SgovBetaSubring : Subring (ℕ → ℝ) where
  carrier := SGovBeta
  zero_mem' := ⟨0, GovBeta.zero⟩
  one_mem' := ⟨1, GovBeta.one⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovBeta.add hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovBeta.mul hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovBeta.neg hF⟩

/-
A governing family is unique.
-/
theorem GovBeta.unique {F G : C(Remainder, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hF : GovBeta F a) (hG : GovBeta G a) : F = G := by
  ext U; specialize hF U; specialize hG U; simp_all +decide [ GovAtU ] ;
  rename_i k; specialize hF k; specialize hG k; obtain ⟨ C, hC ⟩ := hF; obtain ⟨ D, hD ⟩ := hG;
  have h_inf : Set.Infinite ({n : ℕ | 1 ≤ n ∧ |a n - pval (F U) k n| ≤ C * (n : ℝ) ^ (-1 + -k)} ∩ {n : ℕ | 1 ≤ n ∧ |a n - pval (G U) k n| ≤ D * (n : ℝ) ^ (-1 + -k)}) := by
    convert QPCF.Beta.mem_infinite U ( Filter.inter_mem hC hD ) using 1;
  have := QPCF.Beta.beta_coeff_eq_of_governance_intersection a ( F U ) ( G U ) k { n : ℕ | 1 ≤ n ∧ |a n - pval ( F U ) k n| ≤ C * ( n : ℝ ) ^ ( -1 + -k ) } { n : ℕ | 1 ≤ n ∧ |a n - pval ( G U ) k n| ≤ D * ( n : ℝ ) ^ ( -1 + -k ) } h_inf C D ?_ ?_ <;> aesop

/-- The uniquely determined family governing a member of the governance ring. -/
noncomputable def betaFamily (x : SgovBetaSubring) : C(Remainder, ℚ⸨X⸩) :=
  Classical.choose x.2

theorem betaFamily_spec (x : SgovBetaSubring) : GovBeta (betaFamily x) x.1 :=
  Classical.choose_spec x.2

theorem betaFamily_eq_iff {x : SgovBetaSubring} {F : C(Remainder, ℚ⸨X⸩)} :
    betaFamily x = F ↔ GovBeta F x.1 := by
  constructor
  · rintro rfl; exact betaFamily_spec x
  · exact fun h => GovBeta.unique (betaFamily_spec x) h

/-- The β governing-family ring homomorphism. -/
noncomputable def Phi_beta : SgovBetaSubring →+* C(Remainder, ℚ⸨X⸩) where
  toFun := betaFamily
  map_zero' := betaFamily_eq_iff.mpr GovBeta.zero
  map_one' := betaFamily_eq_iff.mpr GovBeta.one
  map_add' x y := betaFamily_eq_iff.mpr (GovBeta.add (betaFamily_spec x) (betaFamily_spec y))
  map_mul' x y := betaFamily_eq_iff.mpr (GovBeta.mul (betaFamily_spec x) (betaFamily_spec y))

@[simp] theorem Phi_beta_apply (x : SgovBetaSubring) : Phi_beta x = betaFamily x := rfl

/-
If an order bound holds on a member set of every free ultrafilter,
then it already holds eventually on `ℕ`.
-/
lemma global_bigOpow_of_forall_free (f : ℕ → ℝ) (e : ℤ)
    (h : ∀ U : Remainder, UBigOpow U f e) : QPCF.BigOpow f e := by
  contrapose! h;
  -- By definition of BigOpow, if there's no constant C such that |f n| ≤ C * n^e for large n, then for every natural number m, there's some n ≥ m such that |f n| > m * n^e.
  have h_seq : ∀ m : ℕ, ∃ n ≥ m, |f n| > m * (n : ℝ) ^ e := by
    contrapose! h;
    exact ⟨ h.choose, Filter.eventually_atTop.mpr ⟨ h.choose, fun n hn => h.choose_spec n hn ⟩ ⟩;
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, U.NeBot ∧ ∀ m : ℕ, {n : ℕ | m ≤ n ∧ |f n| > m * (n : ℝ) ^ e} ∈ U := by
    have h_filter : ∃ F : Filter ℕ, F.NeBot ∧ ∀ m : ℕ, {n : ℕ | m ≤ n ∧ |f n| > m * (n : ℝ) ^ e} ∈ F := by
      refine' ⟨ Filter.generate { { n : ℕ | m ≤ n ∧ |f n| > ( m : ℝ ) * n ^ e } | m : ℕ }, _, _ ⟩ <;> norm_num [ Filter.neBot_iff ];
      · simp +decide [ Filter.ext_iff, Filter.mem_generate_iff ];
        refine' ⟨ ∅, fun s hs hs' => _ ⟩ ; simp_all +decide [ Set.subset_def ];
        choose! m hm using hs;
        obtain ⟨ n, hn ⟩ := h_seq ( Finset.sup hs'.toFinset m + 1 );
        use n;
        intro x hx; specialize hm x hx; rw [ Set.ext_iff ] at hm; specialize hm n; simp_all +decide [ Finset.le_sup ] ;
        exact hm.mp ⟨ by linarith [ Finset.le_sup ( f := m ) ( hs'.mem_toFinset.mpr hx ) ], by exact lt_of_le_of_lt ( mul_le_mul_of_nonneg_right ( mod_cast by linarith [ Finset.le_sup ( f := m ) ( hs'.mem_toFinset.mpr hx ) ] ) ( by positivity ) ) hn.2 ⟩;
      · exact fun m => Filter.mem_generate_of_mem ⟨ m, rfl ⟩;
    obtain ⟨ F, hF₁, hF₂ ⟩ := h_filter;
    obtain ⟨ U, hU ⟩ := Filter.exists_ultrafilter_le F;
    exact ⟨ U, U.neBot, fun m => hU ( hF₂ m ) ⟩;
  use ⟨U, by
    intro S hS;
    have := hU.2 ( Finset.sup ( hS.toFinset ) id + 1 );
    exact Filter.mem_of_superset this fun n hn => by exact Classical.not_not.1 fun hnn => not_lt_of_ge ( Finset.le_sup ( f := id ) <| hS.mem_toFinset.2 hnn ) <| Nat.lt_of_succ_le hn.1;⟩
  generalize_proofs at *;
  rintro ⟨ C, hC ⟩;
  -- Choose $m$ such that $m > C$.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m > C := by
    exact exists_nat_gt C;
  have := U.inter_mem hC ( hU.2 m );
  obtain ⟨ n, hn ⟩ := Filter.nonempty_of_mem this;
  nlinarith [ hn.1.2, hn.2.2, show ( n : ℝ ) ^ e ≥ 0 by positivity ]

/-
The kernel consists exactly of globally flat (negligible) sequences.
-/
theorem Phi_beta_eq_zero_iff (x : SgovBetaSubring) :
    Phi_beta x = 0 ↔ QPCF.Negligible x.1 := by
  constructor;
  · intro h_zero
    have h_gov_zero : GovBeta 0 x.val := by
      have := betaFamily_spec x; aesop;
    rw [negligible_iff_bigOpow];
    intro k
    apply global_bigOpow_of_forall_free
    intro U
    have h_gov_zero_U : GovAtU U 0 x.val := by
      exact h_gov_zero U
    have h_bigOpow_U : UBigOpow U x.val (-k) := by
      have := govAtU_iff_UBigOpow U 0 x.val |>.1 h_gov_zero_U ( k - 1 ) ; aesop;
    exact h_bigOpow_U;
  · intro hx
    have h_gov : GovBeta (0 : C(Remainder, ℚ⸨X⸩)) (fun n => x.val n) := by
      unfold GovBeta; simp +decide [ govAtU_iff_UBigOpow, UBigOpow.of_bigOpow ] ;
      intro U hU N; exact UBigOpow.of_bigOpow _ (by
      exact negligible_iff_bigOpow.mp hx ( N + 1 ) |> fun ⟨ C, hC ⟩ => ⟨ C, hC.mono fun n hn => by ring_nf at *; aesop ⟩);
    exact GovBeta.unique ( betaFamily_spec x ) h_gov

/-! ## R1 (PROVED): finite range of a continuous map to a discrete space -/

lemma finite_range_of_continuous_discrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] (f : Remainder → Y) (hf : Continuous f) :
    (Set.range f).Finite := by
  have hcov : (univ : Set Remainder) ⊆ ⋃ y : Y, f ⁻¹' {y} := by
    intro U _; exact mem_iUnion.2 ⟨f U, rfl⟩
  have hopen : ∀ y : Y, IsOpen (f ⁻¹' {y}) :=
    fun y => (isOpen_discrete _).preimage hf
  obtain ⟨t, ht⟩ := (isCompact_univ (X := Remainder)).elim_finite_subcover
    (fun y : Y => f ⁻¹' {y}) hopen hcov
    -- [adjust] `CompactSpace Remainder` instance name from your β₄ prelude
    -- (`remainder_set_isClosed` + closed-in-compact); if `isCompact_univ`
    -- does not fire directly, use `(remainder_isCompact).elim_finite_subcover`
  refine Set.Finite.subset t.finite_toSet ?_
  rintro y ⟨U, rfl⟩
  obtain ⟨z, hz, hUz⟩ := mem_iUnion₂.1 (ht (mem_univ U))
  simpa using (mem_singleton_iff.1 hUz) ▸ hz

/-! ## R2 (STUB + recipe): coefficient agreement on a basic clopen -/

/-- The β analogue of the Ẑ development's `continuous_cylinder_orderAtLeast`:
continuity of `F` gives, at each `U` and cutoff `K`, a member set whose clopen
freezes all coefficients `≤ K`. -/
lemma beta_coeff_agree_clopen (F : C(Remainder, ℚ⸨X⸩)) (U : Remainder)
    (K : ℤ) :
    ∃ S : Set ℕ, S ∈ U.1 ∧ ∀ V : Remainder, S ∈ V.1 →
      ∀ k : ℤ, k ≤ K → (F V).coeff k = (F U).coeff k := by
  obtain ⟨L, hL⟩ := QPCF.Compactification.order_uniform_bound F
  let A : Set Remainder := {V | ∀ k ∈ Finset.Icc L K,
    (F V).coeff k = (F U).coeff k}
  have hAU : U ∈ A := by simp [A]
  have hAo : IsOpen A := by
    simp only [A, Set.setOf_forall]
    apply isOpen_biInter_finset
    intro k hk
    letI : UniformSpace ℚ := ⊥
    simpa only [Function.comp_apply] using
      ((isOpen_discrete ({(F U).coeff k} : Set ℚ)).preimage
        ((LaurentSeries.uniformContinuous_coeff k).continuous.comp F.continuous))
  have hb := (ultrafilterBasis_is_basis.induced
    (fun V : Remainder => V.1)).exists_subset_of_mem_open hAU hAo
  obtain ⟨B, ⟨B₀, hB₀, rfl⟩, hUB, hBA⟩ := hb
  obtain ⟨S, rfl⟩ := hB₀
  refine ⟨S, hUB, ?_⟩
  intro V hV k hk
  by_cases hkL : k < L
  · rw [hL V k hkL, hL U k hkL]
  · exact hBA hV k (Finset.mem_Icc.mpr ⟨le_of_not_gt hkL, hk⟩)
/- RECIPE.  The agreement set `A := {V | ∀ k ≤ K, (F V).coeff k = (F U).coeff k}`
is the preimage under `F` of a neighborhood of `F U` in the valued topology
(the same neighborhood filter your `continuous_betaGermFunction` proof and the
Ẑ `continuous_cylinder_orderAtLeast` consume — reuse whichever neighborhood
lemma that proof used, in the reverse direction).  `A` is therefore open and
contains `U`.  The basic clopens `{V | S ∈ V}` form a basis of
`Ultrafilter ℕ` (`ultrafilterBasis_isBasis`, Mathlib.Topology.StoneCech), and
bases restrict to subtypes (`IsTopologicalBasis.induced`), so some basic
clopen sits inside `A` around `U`: `∃ S, S ∈ U.1 ∧ betaClopen S ⊆ A`. -/

/-! ## R3 (STUB + recipe): one stage — a finite data-partition of a cofinite
set at cutoff `m` -/

/-- Stage data at cutoff `m`: a finite partition of a cofinite set of `ℕ`,
each piece infinite, with a Laurent value per piece whose coefficients `≤ m`
are shared by `F V` for EVERY free `V` containing the piece. -/
structure RealizationStage (F : C(Remainder, ℚ⸨X⸩)) (m : ℕ) where
  pieces : Finset (Set ℕ)
  disj : ∀ A ∈ pieces, ∀ B ∈ pieces, A ≠ B → A ∩ B = ∅
  cofin : (⋃ A ∈ pieces, A)ᶜ.Finite
  inf : ∀ A ∈ pieces, A.Infinite
  val : Set ℕ → ℚ⸨X⸩
  agree : ∀ A ∈ pieces, ∀ V : Remainder, A ∈ V.1 →
    ∀ k : ℤ, k ≤ (m : ℤ) → (F V).coeff k = (val A).coeff k

private lemma disjointify_pairwise
    {ι : Type*} [Fintype ι] [LinearOrder ι] (S : ι → Set ℕ) :
    ∀ i j, i ≠ j →
      (S i \ ⋃ p, ⋃ (_ : p < i), S p) ∩
        (S j \ ⋃ q, ⋃ (_ : q < j), S q) = ∅ := by
  intro i j hij; ext x; simp +decide [ hij ] ;
  cases lt_or_gt_of_ne hij <;> tauto

private lemma disjointify_covers
    {ι : Type*} [Fintype ι] [LinearOrder ι] (S : ι → Set ℕ) :
    (⋃ i, (S i \ ⋃ j, ⋃ (_ : j < i), S j)) = ⋃ i, S i := by
  ext x; simp +decide [ Set.ext_iff ] ;
  constructor;
  · exact fun ⟨ i, hi, _ ⟩ => ⟨ i, hi ⟩;
  · exact fun ⟨ i, hi ⟩ => ⟨ Finset.min' ( Set.Finite.toFinset ( show Set.Finite { j | x ∈ S j } from Set.toFinite _ ) ) ⟨ i, by simpa using hi ⟩, by simpa using Finset.min'_mem ( Set.Finite.toFinset ( show Set.Finite { j | x ∈ S j } from Set.toFinite _ ) ) ⟨ i, by simpa using hi ⟩, fun j hj => by exact fun hj' => not_lt_of_ge ( Finset.min'_le _ _ ( by simpa using hj' ) ) hj ⟩

private lemma finite_iUnion_of_not_infinite
    {ι : Type*} [Fintype ι] (D : ι → Set ℕ) :
    (⋃ i, ⋃ (_ : ¬ (D i).Infinite), D i).Finite := by
  exact Set.finite_iUnion fun i => Set.finite_iUnion fun hi => Set.not_infinite.mp hi

private lemma complement_infinite_parts_subset
    {ι : Type*} [Fintype ι] (D : ι → Set ℕ) :
    (⋃ i, ⋃ (_ : (D i).Infinite), D i)ᶜ ⊆
      (⋃ i, D i)ᶜ ∪ (⋃ i, ⋃ (_ : ¬ (D i).Infinite), D i) := by
  intro x hx; by_cases h : ∃ i, x ∈ D i <;> simp_all +decide [ Set.compl_iUnion ] ;
  exact Or.inr ( by obtain ⟨ i, hi ⟩ := h; exact ⟨ i, by_contra fun hi' => hx i ( by simpa using hi' ) hi, hi ⟩ )

lemma finite_cover_disjoint_infinite_refinement
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : ι → Set ℕ) (hcofin : (⋃ i, S i)ᶜ.Finite) :
    ∃ pieces : Finset (Set ℕ),
      (∀ A ∈ pieces, ∀ B ∈ pieces, A ≠ B → A ∩ B = ∅) ∧
      (⋃ A ∈ pieces, A)ᶜ.Finite ∧
      (∀ A ∈ pieces, A.Infinite) ∧
      (∀ A ∈ pieces, ∃ i, A ⊆ S i) := by
  classical
  set D : ι → Set ℕ := fun i => S i \ ⋃ j, ⋃ (_ : j < i), S j with hDdef
  set good : Finset ι := Finset.univ.filter (fun i => (D i).Infinite)
    with hgood
  refine ⟨good.image D, ?_, ?_, ?_, ?_⟩
  -- ## 1. pairwise disjointness, from `disjointify_pairwise`
  · rintro A hA B hB hAB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    have hij : i ≠ j := fun h => hAB (by rw [h])
    exact disjointify_pairwise S i j hij
    -- [adjust] if the helper's statement is `Disjoint (D i) (D j)` rather
    -- than `D i ∩ D j = ∅`, close with
    -- `Set.disjoint_iff_inter_eq_empty.mp (disjointify_pairwise S i j hij)`;
    -- if it is ordered (`i < j`), dispatch `lt_trichotomy i j` with
    -- `Set.inter_comm` in the symmetric branch.
  -- ## 2. cofiniteness
  · -- the API-sensitive identity, by hand
    have himg : (⋃ A ∈ good.image D, A) =
        ⋃ i, ⋃ (_ : (D i).Infinite), D i := by
      ext x
      constructor
      · intro hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        obtain ⟨A, hA, hxA⟩ := hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
        have hinf : (D i).Infinite := (Finset.mem_filter.mp hi).2
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hinf, hxA⟩⟩
        -- [adjust] the `simp only` normalizing `⋃ A ∈ (s : Finset _), A`
        -- membership; if the coercion inserts `Finset.mem_coe`, add it to
        -- the simp set.
      · intro hx
        obtain ⟨i, hrest⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hinf, hxi⟩ := Set.mem_iUnion.mp hrest
        refine Set.mem_biUnion ?_ hxi
        exact Finset.mem_image_of_mem D
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinf⟩)
        -- [adjust] `Set.mem_biUnion` for the Finset-bounded union; if the
        -- spelling differs, `simp only [Set.mem_iUnion, exists_prop]` and
        -- provide the witness triple explicitly.
    rw [himg]
    have hDU : (⋃ i, D i) = ⋃ i, S i := disjointify_covers S
    -- [adjust] direction: if the helper states `⋃ S = ⋃ D`, use `.symm`.
    have hcofinD : (⋃ i, D i)ᶜ.Finite := by rw [hDU]; exact hcofin
    exact Set.Finite.subset (hcofinD.union (finite_iUnion_of_not_infinite D))
      (complement_infinite_parts_subset D)
    -- [adjust] assumed shapes:
    --   `complement_infinite_parts_subset D :
    --      (⋃ i, ⋃ (_ : (D i).Infinite), D i)ᶜ ⊆
    --        (⋃ i, D i)ᶜ ∪ (⋃ i, ⋃ (_ : ¬(D i).Infinite), D i)`,
    --   `finite_iUnion_of_not_infinite D :
    --      (⋃ i, ⋃ (_ : ¬(D i).Infinite), D i).Finite`;
    -- if the shapes differ by compl-pushing or a Finset-indexed form, insert
    -- the corresponding `simp only [Set.compl_iUnion]`-style normalization
    -- before `Finite.subset`.
  -- ## 3. every retained piece is infinite
  · rintro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    exact (Finset.mem_filter.mp hi).2
  -- ## 4. parent
  · rintro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨i, Set.diff_subset⟩

lemma exists_realizationStage (F : C(Remainder, ℚ⸨X⸩)) (m : ℕ) :
    Nonempty (RealizationStage F m) := by
  -- For every U choose S U and its coefficient agreement property using beta_coeff_agree_clopen F U (m:ℤ).
  obtain ⟨S, hS⟩ : ∃ S : Remainder → Set ℕ, ∀ U, S U ∈ U.1 ∧ ∀ V, S U ∈ V.1 → ∀ k : ℤ, k ≤ (m : ℤ) → (F V).coeff k = (F U).coeff k := by
    exact ⟨ fun U => Classical.choose ( beta_coeff_agree_clopen F U m ), fun U => Classical.choose_spec ( beta_coeff_agree_clopen F U m ) ⟩;
  -- Compactness gives a finite indexed subcover by basic clopens betaClopen (S U).
  obtain ⟨s, hs⟩ : ∃ s : Finset Remainder, (Set.univ : Set Remainder) ⊆ ⋃ U ∈ s, betaClopen (S U) := by
    have h_compact : IsCompact (Set.univ : Set Remainder) := by
      exact isCompact_univ;
    have := h_compact.elim_finite_subcover ( fun U => betaClopen ( S U ) );
    exact this ( fun U => betaClopen_isOpen _ ) ( fun U _ => Set.mem_iUnion.2 ⟨ U, hS U |>.1 ⟩ );
  obtain ⟨pieces, hpieces⟩ : ∃ pieces : Finset (Set ℕ), (∀ A ∈ pieces, ∀ B ∈ pieces, A ≠ B → A ∩ B = ∅) ∧ (⋃ A ∈ pieces, A)ᶜ.Finite ∧ (∀ A ∈ pieces, A.Infinite) ∧ (∀ A ∈ pieces, ∃ U ∈ s, A ⊆ S U) := by
    have h_finite_union : (⋃ U ∈ s, S U)ᶜ.Finite := by
      exact QPCF.Beta.finite_betaClopen_cover_cofinite s S hs;
    convert finite_cover_disjoint_infinite_refinement ( fun U : s => S U ) _;
    · exact ⟨ fun ⟨ U, hU, h ⟩ => ⟨ ⟨ U, hU ⟩, h ⟩, fun ⟨ ⟨ U, hU ⟩, h ⟩ => ⟨ U, hU, h ⟩ ⟩;
    · exact LinearOrder.lift' ( fun x => Fintype.equivFin s x ) ( by aesop_cat );
    · convert h_finite_union using 1;
      ext; simp [Set.mem_iUnion];
  choose! U hU using hpieces.2.2.2;
  refine' ⟨ ⟨ pieces, hpieces.1, hpieces.2.1, hpieces.2.2.1, fun A => F ( U A ), _ ⟩ ⟩;
  exact fun A hA V hV k hk => hS ( U A ) |>.2 V ( Filter.mem_of_superset hV ( hU A hA |>.2 ) ) k hk

/- RECIPE (your β₄ kernel pattern verbatim, with R2 as the per-point input).
For each `U` take `S_U` from `beta_coeff_agree_clopen F U m`; the
`betaClopen S_U` cover `Remainder`; extract a finite subcover;
`finite_betaClopen_cover_cofinite` makes the union cofinite; disjointify
`A_i := S_{U_i} \ ⋃_{j<i} S_{U_j}` and discard finite pieces (harmless by
`diff_finite_mem_iff` / your prelude (iv); remaining pieces are infinite
since a cofinite union minus finitely many finite pieces still covers a
cofinite set and each surviving piece that were finite would have been
discarded).  Set `val A_i := F U_i`.  The `agree` field: a free `V ∋ A_i` has
`S_{U_i} ∈ V` by upward closure, so R2's conclusion at `U_i` applies to `V`.
Membership of values: every piece is a subset of its parent `S_{U_i}`. -/

/-! ## R4 (PROVED): coefficient bounds from finite range -/

/-- A uniform bound on the `k`-th coefficient over the whole family, from R1
applied to the coefficient map (locally constant by R2, hence continuous into
discrete `ℚ`). -/
noncomputable def coeffBound (F : C(Remainder, ℚ⸨X⸩)) (k : ℤ) : ℝ := by
  classical
  exact if h : (Set.range fun U : Remainder => (F U).coeff k).Finite then
    (h.toFinset.sup' (by
      simp only [Set.Finite.toFinset_nonempty]
      exact ⟨_, Set.mem_range_self (Classical.arbitrary Remainder)⟩)
      fun q => |(q : ℝ)|) + 1
  else 1

lemma coeffBound_pos (F : C(Remainder, ℚ⸨X⸩)) (k : ℤ) :
    0 < coeffBound F k := by
  classical
  unfold coeffBound
  split <;> rename_i hfin
  · have hne : hfin.toFinset.Nonempty := by
      simp only [Set.Finite.toFinset_nonempty]
      exact ⟨_, Set.mem_range_self (Classical.arbitrary Remainder)⟩
    obtain ⟨q, hqmem⟩ := hne
    have hq := Finset.le_sup'_of_le
      (fun q : ℚ => |(q : ℝ)|) hqmem (abs_nonneg (q : ℝ))
    linarith
    -- [adjust] the sup'-membership plumbing; any proof that the sup' of
    -- absolute values is ≥ 0 works
  · norm_num

lemma abs_coeff_le_coeffBound (F : C(Remainder, ℚ⸨X⸩)) (k : ℤ)
    (hfin : (Set.range fun U : Remainder => (F U).coeff k).Finite)
    (U : Remainder) : |(((F U).coeff k : ℚ) : ℝ)| ≤ coeffBound F k := by
  classical
  unfold coeffBound
  rw [dif_pos hfin]
  have hmem : (F U).coeff k ∈ hfin.toFinset := by
    simp [Set.mem_toFinset]
  have := Finset.le_sup' (fun q : ℚ => |(q : ℝ)|) hmem
  linarith

/-! ## R5 (PROVED): the tail arithmetic — the schedule's raison d'être -/

/-- If `n` dominates the sum of the positive-order bounds through `m`, the
whole tail `(N, m]` is one uniform constant times `n^{-(N+1)}`.  The constant
`(∑ k ∈ Finset.Ioc N (max (N+1) 1), coeffBound F k) + 1` depends on `N` and
`F` only — never on `m` or `n`. -/
lemma tail_sum_bound (F : C(Remainder, ℚ⸨X⸩)) (N : ℤ) (m : ℕ) (n : ℕ)
    (M : ℤ → ℝ) (hM : ∀ k, 0 < M k)
    (hn1 : 1 ≤ n)
    (hdom : (∑ k ∈ Finset.Ioc (0 : ℤ) (m : ℤ), M k) ≤ (n : ℝ))
    (c : ℤ → ℝ) (hc : ∀ k ∈ Finset.Ioc N (m : ℤ), |c k| ≤ M k) :
    |∑ k ∈ Finset.Ioc N (m : ℤ), c k * (n : ℝ) ^ (-k)| ≤
      ((∑ k ∈ Finset.Ioc N (max (N + 1) 1), M k) + 1) * (n : ℝ) ^ (-(N + 1)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmono : ∀ e e' : ℤ, e ≤ e' → (n : ℝ) ^ e ≤ (n : ℝ) ^ e' :=
    fun e e' h => zpow_le_zpow_right₀ hnR h
    -- [adjust] the base-≥1 zpow monotonicity name, as in the sweep rounds
  -- split the tail at the cut `t := max (N+1) 1`
  set t : ℤ := max (N + 1) 1 with ht
  have hNt : N ≤ t := le_trans (by omega) (le_max_left _ _)
  by_cases hmt : (m : ℤ) ≤ t
  · -- short tail: every index is in the head range; bound term by term
    have hsub : Finset.Ioc N (m : ℤ) ⊆ Finset.Ioc N t :=
      Finset.Ioc_subset_Ioc le_rfl hmt
    calc |∑ k ∈ Finset.Ioc N (m : ℤ), c k * (n : ℝ) ^ (-k)|
        ≤ ∑ k ∈ Finset.Ioc N (m : ℤ), |c k * (n : ℝ) ^ (-k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc N (m : ℤ), M k * (n : ℝ) ^ (-(N + 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul, abs_of_pos (zpow_pos hnpos _)]
          exact mul_le_mul (hc k hk) (hmono _ _ (by
            have := (Finset.mem_Ioc.1 hk).1; omega)) (le_of_lt (zpow_pos hnpos _))
            (le_of_lt (hM k))
      _ = (∑ k ∈ Finset.Ioc N (m : ℤ), M k) * (n : ℝ) ^ (-(N + 1)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((∑ k ∈ Finset.Ioc N t, M k) + 1) * (n : ℝ) ^ (-(N + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (zpow_pos hnpos _))
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => le_of_lt (hM k))
          linarith
  · have htm : t < (m : ℤ) := lt_of_not_ge hmt
    -- long tail: head `(N, t]` term-by-term; deep part `(t, m]` gains one
    -- full power of `n`, absorbed by `hdom`
    have hsplit : Finset.Ioc N (m : ℤ) =
        Finset.Ioc N t ∪ Finset.Ioc t (m : ℤ) :=
      (Finset.Ioc_union_Ioc_eq_Ioc hNt (le_of_lt htm)).symm
    have hdisj : Disjoint (Finset.Ioc N t) (Finset.Ioc t (m : ℤ)) := by
      simp [Finset.disjoint_left, Finset.mem_Ioc]
      intro k _ hk2 hk3; omega
    rw [hsplit, Finset.sum_union hdisj]
    refine le_trans (abs_add_le _ _) ?_
    have hhead : |∑ k ∈ Finset.Ioc N t, c k * (n : ℝ) ^ (-k)|
        ≤ (∑ k ∈ Finset.Ioc N t, M k) * (n : ℝ) ^ (-(N + 1)) := by
      calc |∑ k ∈ Finset.Ioc N t, c k * (n : ℝ) ^ (-k)|
          ≤ ∑ k ∈ Finset.Ioc N t, |c k * (n : ℝ) ^ (-k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc N t, M k * (n : ℝ) ^ (-(N + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [abs_mul, abs_of_pos (zpow_pos hnpos _)]
            exact mul_le_mul (hc k (Finset.mem_Ioc.mpr ⟨
              (Finset.mem_Ioc.mp hk).1,
              (Finset.mem_Ioc.mp hk).2.trans (le_of_lt htm)⟩)) (hmono _ _ (by
              have := (Finset.mem_Ioc.1 hk).1; omega))
              (le_of_lt (zpow_pos hnpos _)) (le_of_lt (hM k))
        _ = _ := by rw [← Finset.sum_mul]
    have hdeep : |∑ k ∈ Finset.Ioc t (m : ℤ), c k * (n : ℝ) ^ (-k)|
        ≤ (n : ℝ) ^ (-(N + 1)) := by
      calc |∑ k ∈ Finset.Ioc t (m : ℤ), c k * (n : ℝ) ^ (-k)|
          ≤ ∑ k ∈ Finset.Ioc t (m : ℤ), |c k * (n : ℝ) ^ (-k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc t (m : ℤ), M k * (n : ℝ) ^ (-(N + 2)) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [abs_mul, abs_of_pos (zpow_pos hnpos _)]
            refine mul_le_mul (hc k (Finset.mem_Ioc.mpr ⟨
              hNt.trans_lt (Finset.mem_Ioc.mp hk).1,
              (Finset.mem_Ioc.mp hk).2⟩)) (hmono _ _ ?_)
              (le_of_lt (zpow_pos hnpos _)) (le_of_lt (hM k))
            have h1 := (Finset.mem_Ioc.1 hk).1
            have h2 : N + 2 ≤ t + 1 := by omega
            omega
        _ = (∑ k ∈ Finset.Ioc t (m : ℤ), M k) * (n : ℝ) ^ (-(N + 2)) := by
            rw [← Finset.sum_mul]
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-(N + 2)) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt (zpow_pos hnpos _))
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun k _ _ => le_of_lt (hM k))) hdom
            apply Finset.Ioc_subset_Ioc _ le_rfl
            omega
            -- [adjust] `(0:ℤ) ≤ t`: `t = max (N+1) 1 ≥ 1 > 0`; supply via
            -- omega if the subset direction needs `0 ≤ t` explicitly
        _ = (n : ℝ) ^ (-(N + 1)) := by
            have hz := zpow_add₀ (ne_of_gt hnpos) (1 : ℤ) (-(N + 2))
            simp only [zpow_one] at hz
            rw [← hz]
            congr 1
            omega
    calc |∑ k ∈ Finset.Ioc N t, c k * (n : ℝ) ^ (-k)|
          + |∑ k ∈ Finset.Ioc t (m : ℤ), c k * (n : ℝ) ^ (-k)|
        ≤ (∑ k ∈ Finset.Ioc N t, M k) * (n : ℝ) ^ (-(N + 1))
          + (n : ℝ) ^ (-(N + 1)) := add_le_add hhead hdeep
      _ = ((∑ k ∈ Finset.Ioc N t, M k) + 1) * (n : ℝ) ^ (-(N + 1)) := by ring

/-! ## R6 (PROVED): the schedule -/

/-- Thresholds: strictly increasing, dominating the positive-order coefficient
bounds through the stage, and (via `E`) clearing each stage's finite
exceptional set — `E m` is to be instantiated with a bound on stage `m`'s
discarded/uncovered numbers. -/
noncomputable def schedThreshold (M : ℤ → ℝ) (E : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => max (schedThreshold M E m + 1)
      (max (E (m + 1) + 1) (Nat.ceil (∑ k ∈ Finset.Ioc (0 : ℤ) ((m + 1 : ℕ) : ℤ), M k) + 1))

lemma schedThreshold_strictMono (M : ℤ → ℝ) (E : ℕ → ℕ) :
    StrictMono (schedThreshold M E) := by
  apply strictMono_nat_of_lt_succ
  intro m
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- The stage of `n`: the deepest threshold at or below `n`. -/
noncomputable def stageOf (M : ℤ → ℝ) (E : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => schedThreshold M E m ≤ n) n

lemma stageOf_spec (M : ℤ → ℝ) (E : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    schedThreshold M E (stageOf M E n) ≤ n := by
  unfold stageOf
  apply Nat.findGreatest_spec (m := 0)
      (P := fun m => schedThreshold M E m ≤ n)
  · exact Nat.zero_le _
  · simpa [schedThreshold] using hn

lemma stageOf_ge (M : ℤ → ℝ) (E : ℕ → ℕ) (n : ℕ) (m : ℕ)
    (hm : schedThreshold M E m ≤ n) : m ≤ stageOf M E n := by
  unfold stageOf
  apply Nat.le_findGreatest (P := fun j => schedThreshold M E j ≤ n)
  · exact ((schedThreshold_strictMono M E).id_le m).trans hm
  · exact hm

lemma stageOf_tendsto (M : ℤ → ℝ) (E : ℕ → ℕ) :
    Tendsto (stageOf M E) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro m
  exact ⟨schedThreshold M E m, fun n hn => stageOf_ge M E n m hn⟩

/-! ## R7 (STUB + recipe): the refining chain and the sequence -/

lemma realizationStage_succ (F : C(Remainder, ℚ⸨X⸩)) (m : ℕ)
    (P : RealizationStage F m) :
    ∃ R : RealizationStage F (m + 1),
      ∀ A ∈ R.pieces, ∃ B ∈ P.pieces, A ⊆ B := by
  obtain ⟨R, hR⟩ : ∃ R : RealizationStage F (m + 1), ∀ A ∈ R.pieces, ∃ B ∈ P.pieces, A ⊆ B := by
    have := exists_realizationStage F (m + 1)
    obtain ⟨ R, hR ⟩ := this;
    rename_i h₁ h₂ h₃ h₄;
    have h_intersections : ∃ S : Finset (Set ℕ), (∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = ∅) ∧ (⋃ A ∈ S, A)ᶜ.Finite ∧ (∀ A ∈ S, A.Infinite) ∧ (∀ A ∈ S, ∃ B ∈ P.pieces, A ⊆ B) ∧ (∀ A ∈ S, ∃ B ∈ R, A ⊆ B) := by
      obtain ⟨S, hS⟩ : ∃ S : Finset (Set ℕ), (∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = ∅) ∧ (⋃ A ∈ S, A)ᶜ.Finite ∧ (∀ A ∈ S, A.Infinite) ∧ (∀ A ∈ S, ∃ B ∈ P.pieces, A ⊆ B) ∧ (∀ A ∈ S, ∃ B ∈ R, A ⊆ B) := by
        have h_finite_intersections : (⋃ A ∈ P.pieces, ⋃ B ∈ R, A ∩ B)ᶜ.Finite := by
          have h_finite_intersections : (⋃ A ∈ P.pieces, A)ᶜ.Finite ∧ (⋃ A ∈ R, A)ᶜ.Finite := by
            exact ⟨ P.cofin, h₁ ⟩;
          exact Set.Finite.subset ( h_finite_intersections.1.union h_finite_intersections.2 ) fun x hx => by contrapose! hx; aesop;
        convert finite_cover_disjoint_infinite_refinement ( fun p : P.pieces × R => p.1.val ∩ p.2.val ) _ using 1;
        · ext; simp [Finset.mem_product];
          exact fun _ _ _ => ⟨ fun h A hA => ⟨ h.1 A hA, h.2 A hA ⟩, fun h => ⟨ fun A hA => h A hA |>.1, fun A hA => h A hA |>.2 ⟩ ⟩;
        · exact LinearOrder.lift' ( fun x => Fintype.equivFin ( P.pieces × R ) x ) ( by aesop_cat );
        · convert h_finite_intersections using 1;
          ext; simp [Set.mem_iUnion];
      use S;
    obtain ⟨ S, hS₁, hS₂, hS₃, hS₄, hS₅ ⟩ := h_intersections;
    choose! f hf₁ hf₂ using hS₅;
    use ⟨ S, hS₁, hS₂, hS₃, fun A => h₃ ( f A ), fun A hA V hV k hk => h₄ ( f A ) ( hf₁ A hA ) V ( Filter.mem_of_superset hV ( hf₂ A hA ) ) k ( by linarith ) ⟩;
  use R

private noncomputable def refiningChainAux (F : C(Remainder, ℚ⸨X⸩)) :
    ∀ m : ℕ, RealizationStage F m
  | 0 => Classical.choice (exists_realizationStage F 0)
  | m + 1 => (realizationStage_succ F m (refiningChainAux F m)).choose

lemma exists_refining_chain (F : C(Remainder, ℚ⸨X⸩)) :
    ∃ St : ∀ m : ℕ, RealizationStage F m,
      ∀ m, ∀ A ∈ (St (m + 1)).pieces, ∃ B ∈ (St m).pieces, A ⊆ B := by
  classical
  refine ⟨refiningChainAux F, ?_⟩
  intro m A hA
  have hdef : refiningChainAux F (m + 1) =
      (realizationStage_succ F m (refiningChainAux F m)).choose := rfl
  rw [hdef] at hA
  exact (realizationStage_succ F m (refiningChainAux F m)).choose_spec A hA
/- RECIPE.  `Nat.rec`: stage 0 from `exists_realizationStage F 0`; stage m+1:
take a raw stage `R` from `exists_realizationStage F (m+1)` and MEET it with
`St m`: pieces `{A ∩ B | A ∈ R.pieces, B ∈ (St m).pieces}`, discarding finite
intersections (`diff_finite_mem_iff` territory; the union of survivors is
still cofinite since only finitely many finite sets are dropped from a
cofinite union); `val (A ∩ B) := R.val A`; `agree` at cutoff m+1 holds since
a free `V ∋ A ∩ B` contains `A` by upward closure; refinement into `St m` by
the `B`-component, and the discarded-finite pieces cannot contain members of
free ultrafilters, preserving the selection facts downstream. -/


/-! ## Helpers for the diagonal governance assembly -/

lemma stage_piece_mem_ultrafilter {F : C(Remainder, ℚ⸨X⸩)} {m : ℕ}
    (St : RealizationStage F m) (U : Remainder) :
    ∃ A ∈ St.pieces, A ∈ U.1 := by
  by_contra H_contra; push_neg at H_contra;
  -- Since $U$ is an ultrafilter, the complement of the union of $St.pieces$ must be finite by $St.cofin$.
  have h_compl_finite : (⋃ A ∈ St.pieces, A)ᶜ.Finite := by
    exact St.cofin;
  -- Since the complement of the union of $St.pieces$ is finite, it cannot be in $U$ because $U$ is an ultrafilter.
  have h_compl_not_in_U : (⋃ A ∈ St.pieces, A)ᶜ ∉ U.1 := by
    exact fun h => absurd ( U.1.compl_notMem h ) ( by aesop );
  have h_compl_not_in_U : (⋃ A ∈ St.pieces, A) ∉ U.1 := by
    intro h; have := U.1.compl_notMem h; aesop;
  exact h_compl_not_in_U <| by simpa using U.1.compl_notMem_iff.mp ‹_›;

lemma chain_refines_of_le {F : C(Remainder, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces, ∃ B ∈ (St m).pieces, A ⊆ B)
    {m s : ℕ} (hms : m ≤ s) :
    ∀ A ∈ (St s).pieces, ∃ B ∈ (St m).pieces, A ⊆ B := by
  induction s, hms using Nat.le_induction with
  | base => exact fun A hA => ⟨A, hA, subset_rfl⟩
  | succ s hms ih =>
    intro A hA
    obtain ⟨A', hA', hAA'⟩ := href s A hA
    obtain ⟨B, hB, hA'B⟩ := ih A' hA'
    exact ⟨B, hB, hAA'.trans hA'B⟩

lemma deep_piece_subset_selected {F : C(Remainder, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces, ∃ B ∈ (St m).pieces, A ⊆ B)
    {m s : ℕ} (hms : m ≤ s)
    {A : Set ℕ} (hA : A ∈ (St s).pieces)
    {A₀ : Set ℕ} (hA₀ : A₀ ∈ (St m).pieces)
    {n : ℕ} (hnA : n ∈ A) (hnA₀ : n ∈ A₀) :
    A ⊆ A₀ := by
  obtain ⟨B, hB, hAB⟩ := chain_refines_of_le St href hms A hA
  have hBA₀ : B = A₀ := by
    by_contra hne
    have hdisj := (St m).disj B hB A₀ hA₀ hne
    have hn : n ∈ B ∩ A₀ := ⟨hAB hnA, hnA₀⟩
    rw [hdisj] at hn
    exact hn
  exact hBA₀ ▸ hAB

lemma coeff_agree_of_subset {F : C(Remainder, ℚ⸨X⸩)}
    {m s : ℕ} (hms : m ≤ s)
    (Stm : RealizationStage F m) (Sts : RealizationStage F s)
    {A : Set ℕ} (hA : A ∈ Sts.pieces)
    {A₀ : Set ℕ} (hA₀ : A₀ ∈ Stm.pieces) (hsub : A ⊆ A₀)
    {k : ℤ} (hk : k ≤ (m : ℤ)) :
    (Sts.val A).coeff k = (Stm.val A₀).coeff k := by
  obtain ⟨V, hV⟩ := exists_free_ultrafilter_mem_of_infinite (Sts.inf A hA)
  have hV₀ : A₀ ∈ V.1 := Filter.mem_of_superset hV hsub
  have h1 := Sts.agree A hA V hV k (le_trans hk (by exact_mod_cast hms))
  have h2 := Stm.agree A₀ hA₀ V hV₀ k hk
  rw [← h1, h2]

lemma pval_sub_pval_eq_tail (g : ℚ⸨X⸩) (N s' : ℤ) (hNs : N ≤ s') (n : ℕ) :
    QPCF.pval g s' n - QPCF.pval g N n =
      ∑ k ∈ Finset.Ioc N s', ((g.coeff k : ℚ) : ℝ) * (n : ℝ) ^ (-k) := by
  convert sub_eq_iff_eq_add'.mpr _ using 1;
  rw [ pval_eq_finset_sum, pval_eq_finset_sum ];
  by_cases h : HahnSeries.order g ≤ N <;> simp_all +decide [ Finset.sum_Ioc_consecutive ];
  · rw [ ← Finset.sum_union ];
    · rw [ show ( Finset.Icc ( HahnSeries.order g ) s' : Finset ℤ ) = Finset.Icc ( HahnSeries.order g ) N ∪ Finset.Ioc N s' from ?_ ];
      grind +qlia;
    · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by linarith [ Finset.mem_Icc.mp hx₁, Finset.mem_Ioc.mp hx₂ ] ;
  · refine' Finset.sum_subset _ _ <;> intro x hx <;> simp_all +decide [ HahnSeries.coeff_eq_zero_of_lt_order ];
    linarith

lemma coeff_range_finite (F : C(Remainder, ℚ⸨X⸩)) (k : ℤ) :
    (Set.range fun U : Remainder => (F U).coeff k).Finite := by
  letI : UniformSpace ℚ := ⊥
  apply finite_range_of_continuous_discrete
  exact (LaurentSeries.uniformContinuous_coeff k).continuous.comp F.continuous

lemma schedThreshold_pos (M : ℤ → ℝ) (E : ℕ → ℕ) (m : ℕ) :
    1 ≤ schedThreshold M E m := by
  cases m with
  | zero => simp [schedThreshold]
  | succ m =>
      simp only [schedThreshold]
      omega

lemma stageOf_clears_exception (M : ℤ → ℝ) (E : ℕ → ℕ) (n : ℕ)
    (hn : 1 ≤ n) (hs : 0 < stageOf M E n) :
    E (stageOf M E n) ≤ n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have hspec := stageOf_spec M E n hn
  rw [hm] at hspec ⊢
  have hEth : E (m + 1) + 1 ≤ schedThreshold M E (m + 1) := by
    simp only [schedThreshold]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  simp only [Nat.succ_eq_add_one] at hspec ⊢
  exact (Nat.le_of_succ_le hEth).trans hspec

lemma schedule_dominates (M : ℤ → ℝ) (hM : ∀ k, 0 ≤ M k) (E : ℕ → ℕ)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ioc (0 : ℤ) ((stageOf M E n : ℕ) : ℤ), M k) ≤ (n : ℝ) := by
  rcases k : stageOf M E n with ( _ | k ) <;> simp_all +decide [ Finset.sum_Ioc_succ_top ];
  have := k ▸ stageOf_spec M E n hn; simp_all +decide [ schedThreshold ] ;
  exact le_trans ( Nat.le_ceil _ ) ( mod_cast this.2.2.le )

/-- The realized sequence: diagonal selection.  `pieceOf` chooses the stage-`s`
piece containing `n` (junk value `0` off the cofinite domain — cleared by the
schedule's `E`-component once instantiated with the stages' exceptional
bounds). -/
noncomputable def realizedSeq (F : C(Remainder, ℚ⸨X⸩))
    (St : ∀ m : ℕ, RealizationStage F m) (M : ℤ → ℝ) (E : ℕ → ℕ)
    (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ A ∈ (St (stageOf M E n)).pieces, n ∈ A then
    QPCF.pval ((St (stageOf M E n)).val h.choose) ((stageOf M E n : ℕ) : ℤ) n
  else 0

lemma realizedSeq_eq_pval_of_mem {F : C(Remainder, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage F m) (M : ℤ → ℝ) (E : ℕ → ℕ)
    (n : ℕ) {A : Set ℕ}
    (hA : A ∈ (St (stageOf M E n)).pieces) (hnA : n ∈ A) :
    realizedSeq F St M E n =
      QPCF.pval ((St (stageOf M E n)).val A) ((stageOf M E n : ℕ) : ℤ) n := by
  obtain ⟨B, hB⟩ : ∃ B ∈ (St (stageOf M E n)).pieces, n ∈ B ∧ ∀ C ∈ (St (stageOf M E n)).pieces, n ∈ C → C = B := by
    exact ⟨ A, hA, hnA, fun C hC hC' => Classical.not_not.1 fun h => by have := ( St ( stageOf M E n ) ).disj C hC A hA h; exact this.subset ⟨ hC', hnA ⟩ ⟩;
  unfold realizedSeq; simp +decide [ hB.2.2 A hA hnA ] ;
  split_ifs with h;
  · rw [ hB.2.2 _ h.choose_spec.1 h.choose_spec.2 ];
  · exact False.elim <| h ⟨ A, hA, hnA ⟩

/-! ## R8 (STUB + recipe): governance and surjectivity -/

lemma realizedSeq_govAtU (F : C(Remainder, ℚ⸨X⸩))
    (St : ∀ m : ℕ, RealizationStage F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces, ∃ B ∈ (St m).pieces, A ⊆ B)
    (M : ℤ → ℝ) (hM : ∀ k, M k = coeffBound F k) (E : ℕ → ℕ)
    (hE : ∀ m, ∀ n, E m ≤ n → (∃ A ∈ (St m).pieces, n ∈ A))
    (U : Remainder) :
    GovAtU U (F U) (realizedSeq F St M E) := by
  classical
  intro N
  set m₀ : ℕ := max N.toNat 1 with hm₀
  obtain ⟨A₀, hA₀p, hA₀U⟩ := stage_piece_mem_ultrafilter (St m₀) U
  let C : ℝ := (∑ k ∈ Finset.Ioc N (max (N + 1) 1), M k) + 1
  refine ⟨C, ?_⟩
  have hthresh_mem : {n : ℕ | schedThreshold M E m₀ ≤ n} ∈ U.1 := by
    apply U.2
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop (schedThreshold M E m₀)
  have hSmem : (A₀ ∩ {n : ℕ | schedThreshold M E m₀ ≤ n}) ∈ U.1 :=
    Filter.inter_mem hA₀U hthresh_mem
  apply Filter.mem_of_superset hSmem
  rintro n ⟨hnA₀, hnT⟩
  have hn1 : 1 ≤ n := (schedThreshold_pos M E m₀).trans hnT
  refine ⟨hn1, ?_⟩
  have hs_ge : m₀ ≤ stageOf M E n := stageOf_ge M E n m₀ hnT
  have hs_pos : 0 < stageOf M E n := lt_of_lt_of_le (by omega) hs_ge
  have hEclear : E (stageOf M E n) ≤ n :=
    stageOf_clears_exception M E n hn1 hs_pos
  obtain ⟨A, hAp, hnA⟩ := hE (stageOf M E n) n hEclear
  have ha_eq := realizedSeq_eq_pval_of_mem St M E n hAp hnA
  have hsub : A ⊆ A₀ :=
    deep_piece_subset_selected St href hs_ge hAp hA₀p hnA hnA₀
  have hNm₀ : (N : ℤ) ≤ (m₀ : ℤ) := by
    have h1 : N ≤ (N.toNat : ℤ) := Int.self_le_toNat N
    have h2 : (N.toNat : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast le_max_left _ _
    exact h1.trans h2
  have hagree : ∀ k : ℤ, k ≤ N →
      ((St (stageOf M E n)).val A).coeff k = (F U).coeff k := by
    intro k hk
    have h1 := coeff_agree_of_subset hs_ge (St m₀) (St (stageOf M E n))
      hAp hA₀p hsub (hk.trans hNm₀)
    have h2 := (St m₀).agree A₀ hA₀p U hA₀U k (hk.trans hNm₀)
    rw [h1, ← h2]
  have hpc : QPCF.pval ((St (stageOf M E n)).val A) N n =
      QPCF.pval (F U) N n := by
    apply QPCF.pval_congr
    exact hagree
  have hNs : N ≤ ((stageOf M E n : ℕ) : ℤ) :=
    hNm₀.trans (by exact_mod_cast hs_ge)
  have htail := pval_sub_pval_eq_tail ((St (stageOf M E n)).val A) N
    ((stageOf M E n : ℕ) : ℤ) hNs n
  have hcb : ∀ k ∈ Finset.Ioc N ((stageOf M E n : ℕ) : ℤ),
      |((((St (stageOf M E n)).val A).coeff k : ℚ) : ℝ)| ≤ M k := by
    intro k hk
    obtain ⟨V, hV⟩ := exists_free_ultrafilter_mem_of_infinite
      ((St (stageOf M E n)).inf A hAp)
    have heq := (St (stageOf M E n)).agree A hAp V hV k
      (Finset.mem_Ioc.mp hk).2
    rw [← heq, hM k]
    exact abs_coeff_le_coeffBound F k (coeff_range_finite F k) V
  have hdom := schedule_dominates M
    (fun k => by rw [hM k]; exact (coeffBound_pos F k).le) E n hn1
  have hbound := tail_sum_bound F N (stageOf M E n) n M
    (fun k => by rw [hM k]; exact coeffBound_pos F k) hn1 hdom
    (fun k => (((St (stageOf M E n)).val A).coeff k : ℝ)) hcb
  calc
    |realizedSeq F St M E n - QPCF.pval (F U) N n| =
        |QPCF.pval ((St (stageOf M E n)).val A) ((stageOf M E n : ℕ) : ℤ) n -
          QPCF.pval ((St (stageOf M E n)).val A) N n| := by rw [ha_eq, hpc]
    _ = |∑ k ∈ Finset.Ioc N ((stageOf M E n : ℕ) : ℤ),
          ((((St (stageOf M E n)).val A).coeff k : ℚ) : ℝ) * (n : ℝ) ^ (-k)| := by
        rw [htail]
    _ ≤ ((∑ k ∈ Finset.Ioc N (max (N + 1) 1), M k) + 1) *
          (n : ℝ) ^ (-(N + 1)) := hbound
/- RECIPE (the assembly; every ingredient above).  Fix `N : ℤ`; put
`m₀ := N.toNat`.  The `U`-set: `S := A(U, m₀) ∩ {n | schedThreshold M E m₀ ≤ n}`
where `A(U, m₀)` is the unique stage-`m₀` piece in `U`
(`existsUnique_mem_finitePartition` applied to the stage's pieces + cofinite
complement; membership in `U.1` by the partition-selection fact; the tail set
is cofinite hence in `U.1`; intersect).  For `n ∈ S`: `s := stageOf M E n ≥ m₀`
(`stageOf_ge`), `n` clears `E s` (the threshold's `E`-component), so
`realizedSeq` takes the `pval` branch with the stage-`s` piece `B ∋ n`.
Refinement chain (`href`, iterated `s − m₀` times) places `B` inside a
stage-`m₀` piece; since `n ∈ B ∩ A(U, m₀)` and stage-`m₀` pieces partition,
that piece IS `A(U, m₀)`.  A free `V ∋ B` exists (pieces infinite;
`exists_free_ultrafilter_mem_of_infinite`); `V` contains `A(U, m₀)` by upward
closure, so by both stages' `agree` fields the coefficients of
`(St s).val B` and of `F U` AGREE for all `k ≤ N` (route both through `F V`).
Therefore
  `realizedSeq n − pval (F U) N n = ∑_{k ∈ Ioc N s} coeff_k((St s).val B)·n^{-k}`
(the `≤ N` parts cancel; `pval`-additivity over the coefficient split).
Each such coefficient equals `coeff_k (F V)`, bounded by `coeffBound F k`
(`abs_coeff_le_coeffBound`; the finiteness hypothesis from R1 via R2's local
constancy).  `stageOf_spec` + the threshold's ceil-component give
`∑_{k ∈ Ioc 0 s} M k ≤ n`, so `tail_sum_bound` yields the uniform constant
`C_N := (∑_{k ∈ Ioc N (max (N+1) 1)} coeffBound F k) + 1`.  Package with the
`1 ≤ n` clause: `GovAtU U (F U) (realizedSeq …)`. -/



/-- Every continuous Laurent-series family on the remainder is realizable. -/
theorem Phi_beta_surjective : Function.Surjective Phi_beta := by
  classical
  intro F
  obtain ⟨St, href⟩ := exists_refining_chain F
  set E : ℕ → ℕ := fun m =>
    if h : ((St m).cofin.toFinset).Nonempty
    then ((St m).cofin.toFinset).max' h + 1 else 0 with hE_def
  have hE : ∀ m, ∀ n, E m ≤ n → ∃ A ∈ (St m).pieces, n ∈ A := by
    intro m n hn
    by_contra hcon
    push_neg at hcon
    have hnc : n ∈ (⋃ A ∈ (St m).pieces, A)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact hcon
    have hmem : n ∈ (St m).cofin.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hnc
    have hne : ((St m).cofin.toFinset).Nonempty := ⟨n, hmem⟩
    have hle := Finset.le_max' _ n hmem
    rw [hE_def] at hn
    simp only [dif_pos hne] at hn
    omega
  let a := realizedSeq F St (fun k => coeffBound F k) E
  have hgov : GovBeta F a := fun U =>
    realizedSeq_govAtU F St href (fun k => coeffBound F k) (fun _ => rfl) E hE U
  let x : SgovBetaSubring := ⟨a, ⟨F, hgov⟩⟩
  refine ⟨x, ?_⟩
  exact betaFamily_eq_iff.mpr hgov

/-- The two sequence spaces coincide. -/
theorem SBeta_eq_SgovBeta : SBeta = SGovBeta := by
  exact Set.Subset.antisymm SBeta_subset_SgovBeta (fun a ⟨F, hF⟩ => beta_forward F a hF)

/-- The governance subring copied onto the literal carrier `SBeta`. -/
noncomputable def SBetaSubring : Subring (ℕ → ℝ) :=
  SgovBetaSubring.copy SBeta SBeta_eq_SgovBeta

/-- The copied β-resolution subring is equivalent to the governance subring. -/
noncomputable def SBetaSubring_equiv_SgovBetaSubring :
    SBetaSubring ≃+* SgovBetaSubring :=
  RingEquiv.ofBijective (Subring.inclusion (by
    intro a ha
    simpa [SBetaSubring, SgovBetaSubring] using
      (SBeta_subset_SgovBeta (a := a) (by simpa [SBetaSubring] using ha)))) (by
      constructor
      · intro a b h
        apply Subtype.ext
        exact congr_arg (fun z : SgovBetaSubring => z.1) h
      · intro b
        refine ⟨⟨b.1, ?_⟩, rfl⟩
        simpa [SBetaSubring] using
          (show b.1 ∈ SBeta from SBeta_eq_SgovBeta.symm ▸ b.2))

/-- The governing map transported to the literal β-resolution subring. -/
noncomputable def SBetaPhi : SBetaSubring →+* C(Remainder, ℚ⸨X⸩) :=
  Phi_beta.comp SBetaSubring_equiv_SgovBetaSubring.toRingHom

/-- The β quotient isomorphism. -/
noncomputable def theorem_4_4_beta :
    (SBetaSubring ⧸ RingHom.ker SBetaPhi) ≃+* C(Remainder, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective
    (Phi_beta_surjective.comp SBetaSubring_equiv_SgovBetaSubring.surjective)

lemma threadClass_infinite (t : QPCF.ZHat) (M : ℕ) :
    (QPCF.ThreadClass t M).Infinite := by
  exact Set.infinite_of_forall_exists_gt fun n => by
    have := QPCF.ZHat.frequently_ofNat_proj t M;
    rw [ Filter.frequently_atTop ] at this;
    exact Exists.elim ( this ( n + 1 ) ) fun m hm => ⟨ m, hm.2, by linarith ⟩

noncomputable def threadDiagonal (t : QPCF.ZHat) (j : ℕ) : ℕ :=
  Classical.choose (Set.infinite_of_forall_exists_gt
    (fun n => by
      have h := QPCF.ZHat.frequently_ofNat_proj t j
      rw [Filter.frequently_atTop] at h
      obtain ⟨m, hm, hclass⟩ := h (n + 1)
      exact ⟨m, hclass, by omega⟩) |>.exists_gt j)

lemma threadDiagonal_spec (t : QPCF.ZHat) (j : ℕ) :
    threadDiagonal t j ∈ QPCF.ThreadClass t j ∧ j < threadDiagonal t j := by
  unfold threadDiagonal
  exact Classical.choose_spec
    (Set.infinite_of_forall_exists_gt
      (fun n => by
        have h := QPCF.ZHat.frequently_ofNat_proj t j
        rw [Filter.frequently_atTop] at h
        obtain ⟨m, hm, hclass⟩ := h (n + 1)
        exact ⟨m, hclass, by omega⟩) |>.exists_gt j)

lemma exists_free_containing_all_threadClasses (t : QPCF.ZHat) :
    ∃ U : Remainder, ∀ M : ℕ, QPCF.ThreadClass t M ∈ U.1 := by
  classical
  set f : Filter ℕ :=
    Filter.cofinite ⊓ ⨅ M : ℕ, Filter.principal (QPCF.ThreadClass t M) with hf
  have hdir : Directed (· ≥ ·) (QPCF.ThreadClass t) := by
    intro M M'
    exact ⟨max M M', QPCF.ThreadClass.antitone t (le_max_left _ _),
      QPCF.ThreadClass.antitone t (le_max_right _ _)⟩
  have hbasis := Filter.hasBasis_iInf_principal hdir
  have hne : f.NeBot := Filter.neBot_iff.mpr (by
    intro hbot
    have hempty : ({} : Set ℕ) ∈ f := by
      rw [hbot]
      exact Filter.mem_bot
    rw [hf] at hempty
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_inf_iff.1 hempty
    obtain ⟨M, hM⟩ := hbasis.mem_iff.1 hv
    have hsub : QPCF.ThreadClass t M ⊆ uᶜ := by
      intro n hn hnu
      have : n ∈ ({} : Set ℕ) := huv ▸ ⟨hnu, hM.2 hn⟩
      exact this
    exact (threadClass_infinite t M)
      ((Filter.mem_cofinite.1 hu).subset hsub))
  obtain ⟨V, hV⟩ := Filter.exists_ultrafilter_le (f := f)
  refine ⟨⟨V, ?_⟩, ?_⟩
  · exact le_trans hV (hf ▸ inf_le_left)
  · intro M
    have hmem : QPCF.ThreadClass t M ∈ f := by
      rw [hf]
      exact Filter.mem_inf_of_right
        (Filter.mem_iInf_of_mem M (Filter.mem_principal_self _))
    exact hV hmem

/-- Every profinite thread is selected by some free ultrafilter. -/
theorem threadOf_surjective : Function.Surjective threadOf := by
  intro t
  obtain ⟨U, hU⟩ := exists_free_containing_all_threadClasses t
  refine ⟨U, ?_⟩
  apply Subtype.ext
  funext M
  exact (selectedResidue_unique U M (QPCF.ZHat.proj M t) (hU M)).symm

/-- Pullback of a continuous family along the selected-thread projection. -/
noncomputable def betaPullback (G : C(QPCF.ZHat, ℚ⸨X⸩)) :
    C(Remainder, ℚ⸨X⸩) :=
  G.comp ⟨threadOf, continuous_threadOf⟩

lemma pval_eq_on_threadClass (G : C(QPCF.ZHat, ℚ⸨X⸩)) (t : QPCF.ZHat)
    (N : ℤ) : ∃ M : ℕ, ∀ n ∈ QPCF.ThreadClass t M,
      QPCF.pval (G (QPCF.ZHat.ofNat n)) N n = QPCF.pval (G t) N n := by
  obtain ⟨ L, hL ⟩ := QPCF.order_uniform_bound G;
  obtain ⟨ M, hM ⟩ := QPCF.coeff_uniform_level_range G L N;
  use M;
  intro n hn;
  have h_proj : QPCF.ZHat.proj M (QPCF.ZHat.ofNat n) = QPCF.ZHat.proj M t := by
    exact hn;
  apply QPCF.pval_congr;
  grind

/-- Profinite governance induces β-governance by pullback. -/
theorem govC_to_govBeta {G : C(QPCF.ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hG : QPCF.GovC G a) : GovBeta (betaPullback G) a := by
  intro U N
  obtain ⟨C, hC⟩ := hG N
  rw [← Nat.cofinite_eq_atTop] at hC
  obtain ⟨M, hM⟩ := pval_eq_on_threadClass G (threadOf U) N
  have htail : {n : ℕ | 1 ≤ n ∧
      |a n - QPCF.pval (G (QPCF.ZHat.ofNat n)) N n| ≤
        C * (n : ℝ) ^ (-(N + 1))} ∈ U.1 := by
    apply U.2
    have hone : {n : ℕ | 1 ≤ n} ∈ Filter.cofinite := by
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    refine Filter.mem_of_superset (Filter.inter_mem hone hC) ?_
    intro n hn
    exact ⟨hn.1, hn.2⟩
  refine ⟨C, Filter.mem_of_superset
    (Filter.inter_mem (threadClass_threadOf_mem U M) htail) ?_⟩
  intro n hn
  refine ⟨hn.2.1, ?_⟩
  rw [show (betaPullback G) U = G (threadOf U) by rfl, ← hM n hn.1]
  exact hn.2.2

/-- The certified profinite stratum lies in the β-space. -/
theorem SCF_TR'_subset_SBeta : QPCF.SCF_TR' ⊆ SBeta := by
  intro a ha
  rw [QPCF.SCF_TR'_eq_govGenSubring] at ha
  obtain ⟨G, hG⟩ := ha
  exact beta_forward (betaPullback G) a (govC_to_govBeta hG)

/-- On the profinite stratum, the β governing map is pullback along `threadOf`. -/
theorem Phi_beta_intertwines_profinite (x : QPCF.govGenSubring) :
    Phi_beta ⟨x.1, ⟨betaPullback (QPCF.govGenPhi x),
      govC_to_govBeta (QPCF.govGenFamily_spec x)⟩⟩ =
      betaPullback (QPCF.govGenPhi x) := by
  exact GovBeta.unique (betaFamily_spec _) (govC_to_govBeta (QPCF.govGenFamily_spec x))

/-- Projection finale: the profinite theorem embeds as the pullback stratum, and
that stratum is strictly smaller than the β-resolution space. -/
theorem beta_projection_strict_corollary :
    Function.Surjective threadOf ∧
    QPCF.SCF_TR' ⊆ SBeta ∧
    (∀ x : QPCF.govGenSubring,
      Phi_beta ⟨x.1, ⟨betaPullback (QPCF.govGenPhi x),
        govC_to_govBeta (QPCF.govGenFamily_spec x)⟩⟩ =
        betaPullback (QPCF.govGenPhi x)) ∧
    QPCF.SCF_TR' ⊂ SBeta := by
  refine ⟨threadOf_surjective, SCF_TR'_subset_SBeta,
    Phi_beta_intertwines_profinite, SCF_TR'_subset_SBeta, ?_⟩
  intro hsub
  exact regression_R4_square_separator.2
    (hsub regression_R4_square_separator.1)

end QPCF.Beta