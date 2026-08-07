import Gamma.Kernel
import Beta.Main

/-! # γ₃b: realization, ring structure, and quotient theorem -/

namespace QPCF.Gamma

open Filter Topology Set
open scoped BigOperators LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable (B : GoverningStructure)

/-- A polynomial-order bound on a selected `B`-set belonging to `U`. -/
def GammaBigOpow (U : gammaRemainder B) (f : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, ∃ S : BSet B, U.1.Mem S ∧
    ∀ n ∈ S.1, 1 ≤ n → |f n| ≤ C * (n : ℝ) ^ e

lemma gammaGovAt_iff_bigOpow (U : gammaRemainder B) (f : ℚ⸨X⸩)
    (a : ℕ → ℝ) :
    GovAtGamma B U f a ↔
      ∀ N : ℤ, GammaBigOpow B U (fun n => a n - QPCF.pval f N n) (-(N + 1)) := by
  rfl

lemma GammaBigOpow.add (U : gammaRemainder B) {f g : ℕ → ℝ} {e : ℤ}
    (hf : GammaBigOpow B U f e) (hg : GammaBigOpow B U g e) :
    GammaBigOpow B U (fun n => f n + g n) e := by
  obtain ⟨C, S, hS, hf⟩ := hf
  obtain ⟨D, T, hT, hg⟩ := hg
  refine ⟨C + D, ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩,
    U.1.inter_mem hS hT, ?_⟩
  intro n hn hn1
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf n hn.1 hn1) (hg n hn.2 hn1))

lemma GammaBigOpow.mul (U : gammaRemainder B) {f g : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hf : GammaBigOpow B U f e₁) (hg : GammaBigOpow B U g e₂) :
    GammaBigOpow B U (fun n => f n * g n) (e₁ + e₂) := by
  obtain ⟨C, S, hS, hf⟩ := hf
  obtain ⟨D, T, hT, hg⟩ := hg
  refine ⟨C * D, ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩,
    U.1.inter_mem hS hT, ?_⟩
  intro n hn hn1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
  simpa [abs_mul, mul_assoc, mul_left_comm, zpow_add₀ hn0] using
    mul_le_mul (hf n hn.1 hn1) (hg n hn.2 hn1)
      (by positivity) (le_trans (abs_nonneg _) (hf n hn.1 hn1))

lemma GammaBigOpow.mono (U : gammaRemainder B) {f : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hf : GammaBigOpow B U f e₁) (h : e₁ ≤ e₂) :
    GammaBigOpow B U f e₂ := by
  obtain ⟨C, S, hS, hf⟩ := hf
  refine ⟨max C 0, S, hS, ?_⟩
  intro n hn hn1
  exact (hf n hn hn1).trans (mul_le_mul (le_max_left _ _)
    (zpow_le_zpow_right₀ (by exact_mod_cast hn1) h) (by positivity) (by positivity))

lemma GammaBigOpow.of_bigOpow (U : gammaRemainder B) {f : ℕ → ℝ} {e : ℤ}
    (h : QPCF.BigOpow f e) : GammaBigOpow B U f e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  have hfin : ({n : ℕ | N ≤ n}ᶜ).Finite := by
    simpa only [Set.compl_setOf, not_le] using Set.finite_Iio N
  let S : BSet B := ⟨{n | N ≤ n}, cofinite_mem B hfin⟩
  refine ⟨C, S, ?_, ?_⟩
  · exact U.2 S hfin
  · intro n hn hn1
    exact hN n hn

/-- Zero is governed by the zero family. -/
theorem GovGamma.zero : GovGamma B (0 : C(gammaRemainder B, ℚ⸨X⸩)) (fun _ => 0) := by
  intro U N
  refine ⟨0, ⟨Set.univ, QPCF.Gamma.univ_mem B⟩, U.1.univ_mem, ?_⟩
  intro n hn hn1
  simp [QPCF.pval]

/-- One is governed by the constant-one family. -/
theorem GovGamma.one : GovGamma B (1 : C(gammaRemainder B, ℚ⸨X⸩)) (fun _ => 1) := by
  intro U N
  obtain ⟨C, hC⟩ := QPCF.Governs.one N
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
  have hfin : ({n : ℕ | M ≤ n}ᶜ).Finite := by
    simpa only [Set.compl_setOf, not_le] using Set.finite_Iio M
  let S : BSet B := ⟨{n | M ≤ n}, cofinite_mem B hfin⟩
  refine ⟨C, S, U.2 S hfin, ?_⟩
  intro n hn hn1
  exact hM n hn

/-- Governance is closed under negation. -/
theorem GovGamma.neg {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (ha : GovGamma B F a) : GovGamma B (-F) (fun n => -a n) := by
  intro U N
  obtain ⟨C, S, hS, h⟩ := ha U N
  refine ⟨C, S, hS, ?_⟩
  intro n hn hn1
  rw [show (-F) U = -(F U) by rfl, QPCF.pval_neg]
  simpa only [Pi.neg_apply, neg_sub_neg, abs_neg, abs_sub_comm] using h n hn hn1

/-- Governance is closed under addition. -/
theorem GovGamma.add {F G : C(gammaRemainder B, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovGamma B F a) (hb : GovGamma B G b) :
    GovGamma B (F + G) (fun n => a n + b n) := by
  intro U N
  obtain ⟨C, S, hS, ha⟩ := ha U N
  obtain ⟨D, T, hT, hb⟩ := hb U N
  refine ⟨C + D, ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩,
    U.1.inter_mem hS hT, ?_⟩
  intro n hn hn1
  rw [show (F + G) U = F U + G U by rfl, QPCF.pval_add]
  rw [show a n + b n - (QPCF.pval (F U) N n + QPCF.pval (G U) N n) =
    (a n - QPCF.pval (F U) N n) + (b n - QPCF.pval (G U) N n) by ring]
  exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (ha n hn.1 hn1) (hb n hn.2 hn1))

/-- Governance is closed under multiplication. -/
theorem GovGamma.mul {F G : C(gammaRemainder B, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovGamma B F a) (hb : GovGamma B G b) :
    GovGamma B (F * G) (fun n => a n * b n) := by
  intro U N
  let f := F U
  let g := G U
  let L := min f.order g.order
  let M := max N (max (N - L) 1)
  have hfg : GammaBigOpow B U (fun n => (a n - QPCF.pval f M n) *
      (b n - QPCF.pval g M n)) (-(2 * M + 2)) := by
    convert GammaBigOpow.mul B U
      ((gammaGovAt_iff_bigOpow B U f a).1 (ha U) M)
      ((gammaGovAt_iff_bigOpow B U g b).1 (hb U) M) using 1 <;> ring
  have hfg' : GammaBigOpow B U (fun n => (a n - QPCF.pval f M n) *
      QPCF.pval g M n) (-(M + 1 + g.order)) := by
    convert GammaBigOpow.mul B U
      ((gammaGovAt_iff_bigOpow B U f a).1 (ha U) M)
      (GammaBigOpow.of_bigOpow B U (QPCF.pval_bigOpow g M)) using 1 <;> ring
  have hfg'' : GammaBigOpow B U (fun n => QPCF.pval f M n *
      (b n - QPCF.pval g M n)) (-(M + 1 + f.order)) := by
    convert GammaBigOpow.mul B U
      (GammaBigOpow.of_bigOpow B U (QPCF.pval_bigOpow f M))
      ((gammaGovAt_iff_bigOpow B U g b).1 (hb U) M) using 1 <;> ring
  have htrunc : GammaBigOpow B U (fun n => QPCF.pval f M n * QPCF.pval g M n -
      QPCF.pval (f * g) N n) (-(N + 1)) := by
    apply GammaBigOpow.of_bigOpow
    apply QPCF.pval_mul_sub_bigOpow
    all_goals simp [M, L] <;> omega
  have h1 := GammaBigOpow.mono B U hfg (show -(2 * M + 2) ≤ -(N + 1) by simp [M]; omega)
  have h2 := GammaBigOpow.mono B U hfg' (show -(M + 1 + g.order) ≤ -(N + 1) by simp [M, L]; omega)
  have h3 := GammaBigOpow.mono B U hfg'' (show -(M + 1 + f.order) ≤ -(N + 1) by simp [M, L]; omega)
  have hall := GammaBigOpow.add B U (GammaBigOpow.add B U
    (GammaBigOpow.add B U h1 h2) h3) htrunc
  change GammaBigOpow B U (fun n => a n * b n - QPCF.pval (f * g) N n) (-(N + 1))
  convert hall using 2 <;> ring

/-- The continuously governed sequences form a subring. -/
noncomputable def SgovGammaSubring : Subring (ℕ → ℝ) where
  carrier := SGovGamma B
  zero_mem' := ⟨0, GovGamma.zero B⟩
  one_mem' := ⟨1, GovGamma.one B⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovGamma.add B hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovGamma.mul B hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovGamma.neg B hF⟩

/-- A governing family is unique. -/
theorem GovGamma.unique {F G : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hF : GovGamma B F a) (hG : GovGamma B G a) : F = G := by
  ext U k
  obtain ⟨C, S, hS, hFb⟩ := hF U k
  obtain ⟨D, T, hT, hGb⟩ := hG U k
  have hi : (S.1 ∩ T.1).Infinite :=
    mem_infinite B U ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ (U.1.inter_mem hS hT)
  exact gamma_coeff_eq_of_governance_intersection a (F U) (G U) k S.1 T.1 hi C D hFb hGb k le_rfl

/-- The unique family governing a continuously governed sequence. -/
noncomputable def gammaFamily (x : SgovGammaSubring B) :
    C(gammaRemainder B, ℚ⸨X⸩) := Classical.choose x.2

theorem gammaFamily_spec (x : SgovGammaSubring B) :
    GovGamma B (gammaFamily B x) x.1 := Classical.choose_spec x.2

theorem gammaFamily_eq_iff {x : SgovGammaSubring B}
    {F : C(gammaRemainder B, ℚ⸨X⸩)} :
    gammaFamily B x = F ↔ GovGamma B F x.1 := by
  constructor
  · rintro rfl; exact gammaFamily_spec B x
  · exact fun h => GovGamma.unique B (gammaFamily_spec B x) h

/-- The γ governing-family ring homomorphism. -/
noncomputable def Phi_gamma : SgovGammaSubring B →+* C(gammaRemainder B, ℚ⸨X⸩) where
  toFun := gammaFamily B
  map_zero' := gammaFamily_eq_iff B |>.2 (GovGamma.zero B)
  map_one' := gammaFamily_eq_iff B |>.2 (GovGamma.one B)
  map_add' x y := gammaFamily_eq_iff B |>.2
    (GovGamma.add B (gammaFamily_spec B x) (gammaFamily_spec B y))
  map_mul' x y := gammaFamily_eq_iff B |>.2
    (GovGamma.mul B (gammaFamily_spec B x) (gammaFamily_spec B y))

@[simp] theorem Phi_gamma_apply (x : SgovGammaSubring B) :
    Phi_gamma B x = gammaFamily B x := rfl

/-! ## γ realization stages -/

lemma finite_range_of_continuous_discrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] (f : gammaRemainder B → Y) (hf : Continuous f) :
    (Set.range f).Finite := by
  have hcov : (univ : Set (gammaRemainder B)) ⊆ ⋃ y : Y, f ⁻¹' {y} := by
    intro U _; exact mem_iUnion.2 ⟨f U, rfl⟩
  have hopen : ∀ y : Y, IsOpen (f ⁻¹' {y}) :=
    fun y => (isOpen_discrete _).preimage hf
  obtain ⟨t, ht⟩ := (isCompact_univ (X := gammaRemainder B)).elim_finite_subcover
    (fun y : Y => f ⁻¹' {y}) hopen hcov
  refine Set.Finite.subset t.finite_toSet ?_
  rintro y ⟨U, rfl⟩
  obtain ⟨z, hz, hUz⟩ := mem_iUnion₂.1 (ht (mem_univ U))
  simpa using (mem_singleton_iff.1 hUz) ▸ hz

lemma gamma_coeff_agree_clopen (F : C(gammaRemainder B, ℚ⸨X⸩))
    (U : gammaRemainder B) (K : ℤ) :
    ∃ S : BSet B, U.1.Mem S ∧ ∀ V : gammaRemainder B, V.1.Mem S →
      ∀ k : ℤ, k ≤ K → (F V).coeff k = (F U).coeff k := by
  obtain ⟨L, hL⟩ := QPCF.Compactification.order_uniform_bound F
  let A : Set (gammaRemainder B) := {V | ∀ k ∈ Finset.Icc L K,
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
  obtain ⟨C, ⟨S, rfl⟩, hUC, hCA⟩ :=
    (basicClopen_basis B).exists_subset_of_mem_open hAU hAo
  refine ⟨S, hUC, ?_⟩
  intro V hV k hk
  by_cases hkL : k < L
  · rw [hL V k hkL, hL U k hkL]
  · exact hCA hV k (Finset.mem_Icc.mpr ⟨le_of_not_gt hkL, hk⟩)

structure RealizationStage (F : C(gammaRemainder B, ℚ⸨X⸩)) (m : ℕ) where
  pieces : Finset (BSet B)
  disj : ∀ A ∈ pieces, ∀ C ∈ pieces, A ≠ C → A.1 ∩ C.1 = ∅
  cofin : (⋃ A ∈ pieces, A.1)ᶜ.Finite
  inf : ∀ A ∈ pieces, A.1.Infinite
  val : BSet B → ℚ⸨X⸩
  agree : ∀ A ∈ pieces, ∀ V : gammaRemainder B, V.1.Mem A →
    ∀ k : ℤ, k ≤ (m : ℤ) → (F V).coeff k = (val A).coeff k

private def bsetDisjointPiece {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : ι → BSet B) (i : ι) : BSet B :=
  ⟨(S i).1 \ ⋃ j, ⋃ (_ : j < i), (S j).1, by
    classical
    apply B.inter_mem (S i).2
    apply B.compl_mem
    let t : Finset ι := Finset.univ.filter (fun j => j < i)
    have hu : (⋃ j ∈ t, (S j).1) ∈ B := by
      induction t using Finset.induction with
      | empty => simpa using empty_mem B
      | @insert j t hj ih =>
          simpa [hj] using B.union_mem (S j).2 ih
    convert hu using 1
    ext x
    simp [t]⟩

private lemma bsetDisjointPiece_pairwise
    {ι : Type*} [Fintype ι] [LinearOrder ι] (S : ι → BSet B) :
    ∀ i j, i ≠ j →
      (bsetDisjointPiece B S i).1 ∩ (bsetDisjointPiece B S j).1 = ∅ := by
  intro i j hij
  ext x
  simp +decide [bsetDisjointPiece, hij]
  cases lt_or_gt_of_ne hij <;> tauto

private lemma bsetDisjointPiece_covers
    {ι : Type*} [Fintype ι] [LinearOrder ι] (S : ι → BSet B) :
    (⋃ i, (bsetDisjointPiece B S i).1) = ⋃ i, (S i).1 := by
  ext x
  simp +decide [bsetDisjointPiece, Set.ext_iff]
  constructor
  · exact fun ⟨i, hi, _⟩ => ⟨i, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := hx
    let t : Finset ι := Set.Finite.toFinset
      (show Set.Finite {j | x ∈ (S j).1} from Set.toFinite _)
    have ht : t.Nonempty := ⟨i, by simpa [t] using hi⟩
    let j := t.min' ht
    have hj : x ∈ (S j).1 := by
      have := Finset.min'_mem t ht
      simpa [t, j] using this
    refine ⟨j, hj, ?_⟩
    intro q hq
    intro hxq
    have hqt : q ∈ t := by simpa [t] using hxq
    exact not_lt_of_ge (Finset.min'_le t q hqt) hq

private lemma finite_iUnion_of_not_infinite_bset
    {ι : Type*} [Fintype ι] (D : ι → BSet B) :
    (⋃ i, ⋃ (_ : ¬ (D i).1.Infinite), (D i).1).Finite := by
  exact Set.finite_iUnion fun i => Set.finite_iUnion fun hi => Set.not_infinite.mp hi

private lemma complement_infinite_bset_parts_subset
    {ι : Type*} [Fintype ι] (D : ι → BSet B) :
    (⋃ i, ⋃ (_ : (D i).1.Infinite), (D i).1)ᶜ ⊆
      (⋃ i, (D i).1)ᶜ ∪
        (⋃ i, ⋃ (_ : ¬ (D i).1.Infinite), (D i).1) := by
  intro x hx
  by_cases h : ∃ i, x ∈ (D i).1
  · right
    obtain ⟨i, hi⟩ := h
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_cases hinf : (D i).1.Infinite
    · exact False.elim (hx (Set.mem_iUnion.mpr ⟨i,
        Set.mem_iUnion.mpr ⟨hinf, hi⟩⟩))
    · exact Set.mem_iUnion.mpr ⟨hinf, hi⟩
  · left
    simpa only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] using h

lemma finite_cover_disjoint_infinite_refinement
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : ι → BSet B) (hcofin : (⋃ i, (S i).1)ᶜ.Finite) :
    ∃ pieces : Finset (BSet B),
      (∀ A ∈ pieces, ∀ C ∈ pieces, A ≠ C → A.1 ∩ C.1 = ∅) ∧
      (⋃ A ∈ pieces, A.1)ᶜ.Finite ∧
      (∀ A ∈ pieces, A.1.Infinite) ∧
      (∀ A ∈ pieces, ∃ i, A.1 ⊆ (S i).1) := by
  classical
  let D : ι → BSet B := bsetDisjointPiece B S
  let good : Finset ι := Finset.univ.filter (fun i => (D i).1.Infinite)
  refine ⟨good.image D, ?_, ?_, ?_, ?_⟩
  · rintro A hA C hC hAC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    have hij : i ≠ j := fun h => hAC (by rw [h])
    exact bsetDisjointPiece_pairwise B S i j hij
  · have himg : (⋃ A ∈ good.image D, A.1) =
        ⋃ i, ⋃ (_ : (D i).1.Infinite), (D i).1 := by
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨A, hA, hxA⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
        exact ⟨i, (Finset.mem_filter.mp hi).2, hxA⟩
      · rintro ⟨i, hinf, hxi⟩
        exact ⟨D i, Finset.mem_image_of_mem D
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinf⟩), hxi⟩
    rw [himg]
    have hcofinD : (⋃ i, (D i).1)ᶜ.Finite := by
      rw [show (⋃ i, (D i).1) = ⋃ i, (S i).1 from bsetDisjointPiece_covers B S]
      exact hcofin
    exact Set.Finite.subset
      (hcofinD.union (finite_iUnion_of_not_infinite_bset B D))
      (complement_infinite_bset_parts_subset B D)
  · rintro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    exact (Finset.mem_filter.mp hi).2
  · rintro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨i, fun x hx => hx.1⟩

lemma exists_realizationStage (F : C(gammaRemainder B, ℚ⸨X⸩)) (m : ℕ) :
    Nonempty (RealizationStage B F m) := by
  classical
  choose S hS using fun U => gamma_coeff_agree_clopen B F U (m : ℤ)
  obtain ⟨s, hs⟩ : ∃ s : Finset (gammaRemainder B),
      (Set.univ : Set (gammaRemainder B)) ⊆
        ⋃ U ∈ s, basicClopen B (S U) := by
    exact (isCompact_univ (X := gammaRemainder B)).elim_finite_subcover
      (fun U => basicClopen B (S U))
      (fun U => (basicClopen_isClopen B (S U)).isOpen)
      (fun U _ => Set.mem_iUnion.mpr ⟨U, hS U |>.1⟩)
  have hcofin : (⋃ U ∈ s, (S U).1)ᶜ.Finite :=
    cofinite_union_of_basicClopen_cover B s S hs
  letI : LinearOrder s := LinearOrder.lift' (fun x => Fintype.equivFin s x)
    (Fintype.equivFin s).injective
  obtain ⟨pieces, hdisj, hcofin', hinf, hparent⟩ :=
    finite_cover_disjoint_infinite_refinement B (fun U : s => S U) (by
      rw [show (⋃ U : s, (S U).1) = ⋃ U ∈ s, (S U).1 by
        ext x
        constructor
        · rintro hx
          obtain ⟨U, hxU⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨U.1,
            Set.mem_iUnion.mpr ⟨U.2, hxU⟩⟩
        · rintro hx
          obtain ⟨U, hx⟩ := Set.mem_iUnion.mp hx
          obtain ⟨hUs, hxU⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨⟨U, hUs⟩, hxU⟩]
      exact hcofin)
  choose parent hparentSub using hparent
  refine ⟨⟨pieces, hdisj, hcofin', hinf,
    fun A => if hA : A ∈ pieces then F (parent A hA) else 0, ?_⟩⟩
  intro A hA V hVA k hk
  simp only [dif_pos hA]
  exact (hS (parent A hA)).2 V
    (V.1.superset_mem (hparentSub A hA) hVA) k hk

lemma realizationStage_succ (F : C(gammaRemainder B, ℚ⸨X⸩)) (m : ℕ)
    (P : RealizationStage B F m) :
    ∃ R : RealizationStage B F (m + 1),
      ∀ A ∈ R.pieces, ∃ C ∈ P.pieces, A.1 ⊆ C.1 := by
  classical
  obtain ⟨Q⟩ := exists_realizationStage B F (m + 1)
  let I := P.pieces ×ˢ Q.pieces
  let T : I → BSet B := fun i =>
    ⟨(i.val.1).1 ∩ (i.val.2).1, B.inter_mem (i.val.1).2 (i.val.2).2⟩
  letI : LinearOrder I := LinearOrder.lift' (fun x => Fintype.equivFin I x)
    (Fintype.equivFin I).injective
  have hcofin : (⋃ i : I, (T i).1)ᶜ.Finite := by
    apply Set.Finite.subset (P.cofin.union Q.cofin)
    intro x hx
    by_cases hp : ∃ C ∈ P.pieces, x ∈ C.1
    · by_cases hq : ∃ D ∈ Q.pieces, x ∈ D.1
      · obtain ⟨C, hCP, hxC⟩ := hp
        obtain ⟨D, hDQ, hxD⟩ := hq
        have hi : (C, D) ∈ I := by exact Finset.mem_product.mpr ⟨hCP, hDQ⟩
        have hxi : x ∈ (T ⟨(C, D), hi⟩).1 := ⟨hxC, hxD⟩
        exact False.elim (hx (Set.mem_iUnion.mpr ⟨_, hxi⟩))
      · right
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro D hDQ hxD
        exact hq ⟨D, hDQ, hxD⟩
    · left
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro C hCP hxC
      exact hp ⟨C, hCP, hxC⟩
  obtain ⟨pieces, hdisj, hcofin', hinf, hparent⟩ :=
    finite_cover_disjoint_infinite_refinement B T hcofin
  choose parent hparentSub using hparent
  refine ⟨⟨pieces, hdisj, hcofin', hinf,
    fun A => if hA : A ∈ pieces then Q.val (parent A hA).val.2 else 0, ?_⟩, ?_⟩
  · intro A hA V hVA k hk
    simp only [dif_pos hA]
    apply Q.agree (parent A hA).val.2
      (Finset.mem_product.mp (parent A hA).property).2 V
      (V.1.superset_mem (fun x hx => (hparentSub A hA hx).2) hVA) k
    omega
  · intro A hA
    exact ⟨(parent A hA).val.1,
      (Finset.mem_product.mp (parent A hA).property).1,
      fun x hx => (hparentSub A hA hx).1⟩

private noncomputable def refiningChainAux
    (F : C(gammaRemainder B, ℚ⸨X⸩)) :
    ∀ m : ℕ, RealizationStage B F m
  | 0 => Classical.choice (exists_realizationStage B F 0)
  | m + 1 => (realizationStage_succ B F m (refiningChainAux F m)).choose

lemma exists_refining_chain (F : C(gammaRemainder B, ℚ⸨X⸩)) :
    ∃ St : ∀ m : ℕ, RealizationStage B F m,
      ∀ m, ∀ A ∈ (St (m + 1)).pieces,
        ∃ C ∈ (St m).pieces, A.1 ⊆ C.1 := by
  classical
  refine ⟨refiningChainAux B F, ?_⟩
  intro m A hA
  exact (realizationStage_succ B F m (refiningChainAux B F m)).choose_spec A hA

lemma stage_piece_mem_ultrafilter {F : C(gammaRemainder B, ℚ⸨X⸩)} {m : ℕ}
    (St : RealizationStage B F m) (U : gammaRemainder B) :
    ∃ A ∈ St.pieces, U.1.Mem A := by
  let A : BSet B → BSet B := id
  have hp : Set.PairwiseDisjoint (↑St.pieces : Set (BSet B))
      (fun C => C.1) := by
    intro C hC D hD hne
    exact Set.disjoint_iff_inter_eq_empty.mpr (St.disj C hC D hD hne)
  obtain ⟨A, hA, -⟩ := existsUnique_mem_finitePartition B U St.pieces A hp St.cofin
  exact ⟨A, hA.1, hA.2⟩

lemma chain_refines_of_le {F : C(gammaRemainder B, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage B F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces,
      ∃ C ∈ (St m).pieces, A.1 ⊆ C.1)
    {m s : ℕ} (hms : m ≤ s) :
    ∀ A ∈ (St s).pieces, ∃ C ∈ (St m).pieces, A.1 ⊆ C.1 := by
  induction s, hms using Nat.le_induction with
  | base => exact fun A hA => ⟨A, hA, subset_rfl⟩
  | succ s hms ih =>
    intro A hA
    obtain ⟨A', hA', hAA'⟩ := href s A hA
    obtain ⟨C, hC, hA'C⟩ := ih A' hA'
    exact ⟨C, hC, hAA'.trans hA'C⟩

lemma deep_piece_subset_selected {F : C(gammaRemainder B, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage B F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces,
      ∃ C ∈ (St m).pieces, A.1 ⊆ C.1)
    {m s : ℕ} (hms : m ≤ s)
    {A : BSet B} (hA : A ∈ (St s).pieces)
    {A₀ : BSet B} (hA₀ : A₀ ∈ (St m).pieces)
    {n : ℕ} (hnA : n ∈ A.1) (hnA₀ : n ∈ A₀.1) : A.1 ⊆ A₀.1 := by
  obtain ⟨C, hC, hAC⟩ := chain_refines_of_le B St href hms A hA
  have hCA₀ : C = A₀ := by
    by_contra hne
    have hd := (St m).disj C hC A₀ hA₀ hne
    have : n ∈ C.1 ∩ A₀.1 := ⟨hAC hnA, hnA₀⟩
    rw [hd] at this
    exact this
  exact hCA₀ ▸ hAC

lemma coeff_agree_of_subset {F : C(gammaRemainder B, ℚ⸨X⸩)}
    {m s : ℕ} (hms : m ≤ s)
    (Stm : RealizationStage B F m) (Sts : RealizationStage B F s)
    {A : BSet B} (hA : A ∈ Sts.pieces)
    {A₀ : BSet B} (hA₀ : A₀ ∈ Stm.pieces) (hsub : A.1 ⊆ A₀.1)
    {k : ℤ} (hk : k ≤ (m : ℤ)) :
    (Sts.val A).coeff k = (Stm.val A₀).coeff k := by
  obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B A.2 (Sts.inf A hA)
  have hV₀ : V.1.Mem A₀ := V.1.superset_mem hsub hV
  have h1 := Sts.agree A hA V hV k (le_trans hk (by exact_mod_cast hms))
  have h2 := Stm.agree A₀ hA₀ V hV₀ k hk
  rw [← h1, h2]

lemma pval_sub_pval_eq_tail (g : ℚ⸨X⸩) (N s' : ℤ) (hNs : N ≤ s') (n : ℕ) :
    QPCF.pval g s' n - QPCF.pval g N n =
      ∑ k ∈ Finset.Ioc N s', ((g.coeff k : ℚ) : ℝ) * (n : ℝ) ^ (-k) :=
  QPCF.Beta.pval_sub_pval_eq_tail g N s' hNs n

noncomputable def coeffBound (F : C(gammaRemainder B, ℚ⸨X⸩)) (k : ℤ) : ℝ := by
  classical
  letI : UniformSpace ℚ := ⊥
  let h := finite_range_of_continuous_discrete B
    (fun U : gammaRemainder B => (F U).coeff k)
    ((LaurentSeries.uniformContinuous_coeff k).continuous.comp F.continuous)
  exact (h.toFinset.sup' (by
    simp only [Set.Finite.toFinset_nonempty]
    exact ⟨_, Set.mem_range_self (Classical.arbitrary (gammaRemainder B))⟩)
    fun q => |(q : ℝ)|) + 1

lemma coeffBound_pos (F : C(gammaRemainder B, ℚ⸨X⸩)) (k : ℤ) :
    0 < coeffBound B F k := by
  classical
  letI : UniformSpace ℚ := ⊥
  unfold coeffBound
  let h := finite_range_of_continuous_discrete B
    (fun U : gammaRemainder B => (F U).coeff k)
    ((LaurentSeries.uniformContinuous_coeff k).continuous.comp F.continuous)
  have hne : h.toFinset.Nonempty := by
    simp only [Set.Finite.toFinset_nonempty]
    exact ⟨_, Set.mem_range_self (Classical.arbitrary (gammaRemainder B))⟩
  obtain ⟨q, hq⟩ := hne
  have := Finset.le_sup'_of_le (fun q : ℚ => |(q : ℝ)|) hq (abs_nonneg (q : ℝ))
  linarith

lemma abs_coeff_le_coeffBound (F : C(gammaRemainder B, ℚ⸨X⸩)) (k : ℤ)
    (U : gammaRemainder B) : |(((F U).coeff k : ℚ) : ℝ)| ≤ coeffBound B F k := by
  classical
  letI : UniformSpace ℚ := ⊥
  unfold coeffBound
  let h := finite_range_of_continuous_discrete B
    (fun V : gammaRemainder B => (F V).coeff k)
    ((LaurentSeries.uniformContinuous_coeff k).continuous.comp F.continuous)
  have hmem : (F U).coeff k ∈ h.toFinset := by simp [Set.mem_toFinset]
  have := Finset.le_sup' (fun q : ℚ => |(q : ℝ)|) hmem
  linarith

noncomputable def realizedSeq (F : C(gammaRemainder B, ℚ⸨X⸩))
    (St : ∀ m : ℕ, RealizationStage B F m) (M : ℤ → ℝ) (E : ℕ → ℕ)
    (n : ℕ) : ℝ := by
  classical
  let s := QPCF.Beta.stageOf M E n
  exact if h : ∃ A ∈ (St s).pieces, n ∈ A.1 then
    QPCF.pval ((St s).val h.choose) (s : ℤ) n
  else 0

lemma realizedSeq_eq_pval_of_mem {F : C(gammaRemainder B, ℚ⸨X⸩)}
    (St : ∀ m : ℕ, RealizationStage B F m) (M : ℤ → ℝ) (E : ℕ → ℕ)
    (n : ℕ) {A : BSet B}
    (hA : A ∈ (St (QPCF.Beta.stageOf M E n)).pieces) (hnA : n ∈ A.1) :
    realizedSeq B F St M E n =
      QPCF.pval ((St (QPCF.Beta.stageOf M E n)).val A)
        (QPCF.Beta.stageOf M E n : ℤ) n := by
  classical
  unfold realizedSeq
  dsimp only
  split_ifs with h
  · have hp := h.choose_spec
    have heq : h.choose = A := by
      by_contra hne
      have hd := (St (QPCF.Beta.stageOf M E n)).disj
        h.choose hp.1 A hA hne
      have : n ∈ h.choose.1 ∩ A.1 := ⟨hp.2, hnA⟩
      rw [hd] at this
      exact this
    rw [heq]
  · exact False.elim (h ⟨A, hA, hnA⟩)

lemma realizedSeq_govAtU (F : C(gammaRemainder B, ℚ⸨X⸩))
    (St : ∀ m : ℕ, RealizationStage B F m)
    (href : ∀ m, ∀ A ∈ (St (m + 1)).pieces,
      ∃ C ∈ (St m).pieces, A.1 ⊆ C.1)
    (M : ℤ → ℝ) (hM : ∀ k, M k = coeffBound B F k) (E : ℕ → ℕ)
    (hE : ∀ m n, E m ≤ n → ∃ A ∈ (St m).pieces, n ∈ A.1)
    (U : gammaRemainder B) :
    GovAtGamma B U (F U) (realizedSeq B F St M E) := by
  classical
  intro N
  let m₀ : ℕ := max N.toNat 1
  obtain ⟨A₀, hA₀p, hA₀U⟩ := stage_piece_mem_ultrafilter B (St m₀) U
  let C : ℝ := (∑ k ∈ Finset.Ioc N (max (N + 1) 1), M k) + 1
  let T : BSet B :=
    ⟨A₀.1 ∩ (bsetTail B (QPCF.Beta.schedThreshold M E m₀)).1,
      B.inter_mem A₀.2 (bsetTail B _).2⟩
  refine ⟨C, T, U.1.inter_mem hA₀U
    (mem_bsetTail B U (QPCF.Beta.schedThreshold M E m₀)), ?_⟩
  intro n hn hn1
  have hnT : QPCF.Beta.schedThreshold M E m₀ ≤ n := hn.2
  have hs_ge : m₀ ≤ QPCF.Beta.stageOf M E n :=
    QPCF.Beta.stageOf_ge M E n m₀ hnT
  have hs_pos : 0 < QPCF.Beta.stageOf M E n :=
    lt_of_lt_of_le (by simp [m₀]) hs_ge
  have hEclear : E (QPCF.Beta.stageOf M E n) ≤ n :=
    QPCF.Beta.stageOf_clears_exception M E n hn1 hs_pos
  obtain ⟨A, hAp, hnA⟩ := hE (QPCF.Beta.stageOf M E n) n hEclear
  have ha_eq := realizedSeq_eq_pval_of_mem B St M E n hAp hnA
  have hsub : A.1 ⊆ A₀.1 :=
    deep_piece_subset_selected B St href hs_ge hAp hA₀p hnA hn.1
  have hNm₀ : N ≤ (m₀ : ℤ) := by
    exact (Int.self_le_toNat N).trans (by exact_mod_cast le_max_left N.toNat 1)
  have hagree : ∀ k : ℤ, k ≤ N →
      ((St (QPCF.Beta.stageOf M E n)).val A).coeff k = (F U).coeff k := by
    intro k hk
    have h1 := coeff_agree_of_subset B hs_ge (St m₀)
      (St (QPCF.Beta.stageOf M E n)) hAp hA₀p hsub (hk.trans hNm₀)
    have h2 := (St m₀).agree A₀ hA₀p U hA₀U k (hk.trans hNm₀)
    rw [h1, ← h2]
  have hpc : QPCF.pval ((St (QPCF.Beta.stageOf M E n)).val A) N n =
      QPCF.pval (F U) N n := QPCF.pval_congr hagree
  have hNs : N ≤ (QPCF.Beta.stageOf M E n : ℤ) :=
    hNm₀.trans (by exact_mod_cast hs_ge)
  have htail := pval_sub_pval_eq_tail
    ((St (QPCF.Beta.stageOf M E n)).val A) N
    (QPCF.Beta.stageOf M E n : ℤ) hNs n
  have hcb : ∀ k ∈ Finset.Ioc N (QPCF.Beta.stageOf M E n : ℤ),
      |((((St (QPCF.Beta.stageOf M E n)).val A).coeff k : ℚ) : ℝ)| ≤ M k := by
    intro k hk
    obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B A.2
      ((St (QPCF.Beta.stageOf M E n)).inf A hAp)
    have heq := (St (QPCF.Beta.stageOf M E n)).agree A hAp V hV k
      (Finset.mem_Ioc.mp hk).2
    rw [← heq, hM k]
    exact abs_coeff_le_coeffBound B F k V
  have hdom := QPCF.Beta.schedule_dominates M
    (fun k => by rw [hM k]; exact (coeffBound_pos B F k).le) E n hn1
  have hbound := QPCF.Beta.tail_sum_bound
    (0 : C(QPCF.Beta.Remainder, ℚ⸨X⸩)) N (QPCF.Beta.stageOf M E n) n M
    (fun k => by rw [hM k]; exact coeffBound_pos B F k) hn1 hdom
    (fun k => (((St (QPCF.Beta.stageOf M E n)).val A).coeff k : ℝ)) hcb
  calc
    |realizedSeq B F St M E n - QPCF.pval (F U) N n| =
        |QPCF.pval ((St (QPCF.Beta.stageOf M E n)).val A)
          (QPCF.Beta.stageOf M E n : ℤ) n -
          QPCF.pval ((St (QPCF.Beta.stageOf M E n)).val A) N n| := by
            rw [ha_eq, hpc]
    _ = |∑ k ∈ Finset.Ioc N (QPCF.Beta.stageOf M E n : ℤ),
          ((((St (QPCF.Beta.stageOf M E n)).val A).coeff k : ℚ) : ℝ) *
            (n : ℝ) ^ (-k)| := by rw [htail]
    _ ≤ C * (n : ℝ) ^ (-(N + 1)) := hbound

/-- Every continuous Laurent-series family on the γ-remainder is realizable. -/
theorem Phi_gamma_surjective : Function.Surjective (Phi_gamma B) := by
  classical
  intro F
  obtain ⟨St, href⟩ := exists_refining_chain B F
  let E : ℕ → ℕ := fun m =>
    if h : St m |>.cofin.toFinset.Nonempty
    then (St m |>.cofin.toFinset).max' h + 1 else 0
  have hE : ∀ m n, E m ≤ n → ∃ A ∈ (St m).pieces, n ∈ A.1 := by
    intro m n hn
    by_contra hcon
    push_neg at hcon
    have hnc : n ∈ (⋃ A ∈ (St m).pieces, A.1)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact hcon
    have hmem : n ∈ (St m).cofin.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hnc
    have hne : (St m).cofin.toFinset.Nonempty := ⟨n, hmem⟩
    have hle := Finset.le_max' _ n hmem
    simp only [E, dif_pos hne] at hn
    omega
  let a := realizedSeq B F St (fun k => coeffBound B F k) E
  have hgov : GovGamma B F a := fun U => realizedSeq_govAtU B F St href
    (fun k => coeffBound B F k) (fun _ => rfl) E hE U
  let x : SgovGammaSubring B := ⟨a, ⟨F, hgov⟩⟩
  refine ⟨x, ?_⟩
  exact gammaFamily_eq_iff B |>.2 hgov

/-- Resolution and continuous governance coincide. -/
theorem SGamma_eq_SGovGamma : SGamma B = SGovGamma B := by
  exact Set.Subset.antisymm (SGamma_subset_SGovGamma B)
    (fun a ⟨F, hF⟩ => gamma_forward B F a hF)

/-- The governance subring copied onto the literal γ-resolution carrier. -/
noncomputable def SGammaSubring : Subring (ℕ → ℝ) :=
  (SgovGammaSubring B).copy (SGamma B) (SGamma_eq_SGovGamma B)

/-- The copied γ-resolution subring is equivalent to its governance model. -/
noncomputable def SGammaSubring_equiv_SgovGammaSubring :
    SGammaSubring B ≃+* SgovGammaSubring B :=
  RingEquiv.ofBijective (Subring.inclusion (by
    intro a ha
    simpa [SGammaSubring, SgovGammaSubring] using
      (SGamma_subset_SGovGamma B (a := a) (by simpa [SGammaSubring] using ha)))) (by
      constructor
      · intro a b h
        apply Subtype.ext
        exact congr_arg (fun z : SgovGammaSubring B => z.1) h
      · intro b
        refine ⟨⟨b.1, ?_⟩, rfl⟩
        simpa [SGammaSubring] using
          (show b.1 ∈ SGamma B from (SGamma_eq_SGovGamma B).symm ▸ b.2))

/-- The governing map transported to the literal γ-resolution subring. -/
noncomputable def SGammaPhi : SGammaSubring B →+* C(gammaRemainder B, ℚ⸨X⸩) :=
  (Phi_gamma B).comp (SGammaSubring_equiv_SgovGammaSubring B).toRingHom

/-- The γ quotient isomorphism. -/
noncomputable def theorem_gamma :
    (SGammaSubring B ⧸ RingHom.ker (SGammaPhi B)) ≃+*
      C(gammaRemainder B, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective
    ((Phi_gamma_surjective B).comp
      (SGammaSubring_equiv_SgovGammaSubring B).surjective)

end QPCF.Gamma
