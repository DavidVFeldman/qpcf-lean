import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalGaussMap
import RequestProject.QPCF.FormalContinuedFraction
import RequestProject.QPCF.LaurentRational
import RequestProject.QPCF.Lemma51
import RequestProject.QPCF.Compactness

/-!
# Lemma 5.2 / 5.3 / Corollary 5.4 in concrete `e_j` (degree-function) form

This file assembles the **degree-growth** results of Section 5 in their concrete form,
built on the *arithmetic* formal Gauss map of `RequestProject.QPCF.Lemma51`.

The paper's formal partial quotients `af_j = ⌊Gᵏf⌋` are computed with the **arithmetic**
Gauss map: the floor rounds the rational constant term to an integer.  Its degree
`e_j = deg af_j` (as a quasi-polynomial in `n`) equals `-order` of the arithmetic floor of
the `j`-th iterate.  We package:

* `afloorG` / `afractG` / `agaussG` — the arithmetic floor / fractional part / Gauss map
  defined for **all** Laurent series (extending `RequestProject.QPCF.Lemma51.afract`, which
  is only correct in the rational-constant phase `order ≥ 0`, by additionally stripping the
  polynomial part `truncLT 0`).
* `edeg f j` — the degree `e_j` of the `j`-th arithmetic formal partial quotient.
* `lemma_5_2` — **Lemma 5.2 (pointwise degree growth)**: for irrational `f`, the partial
  sums `∑_{j<K} e_j` exceed every bound.  The connection to irrationality goes through
  Lemma 5.1 (`lemma_5_1`, the run bound): a rational-constant phase is exhausted after
  finitely many steps, so positive-degree partial quotients occur infinitely often.
* `lemma_5_3` / `corollary_5_4` — **Lemma 5.3 / Corollary 5.4 (uniform degree growth)**:
  the compactness upgrade (via `uniform_of_pointwise` / `uniform_of_pointwise₂`) of the
  pointwise statement over a compact parameter space `X` (the paper's `Ẑ`), for the
  concrete `e_j` degree functions of a family, given that each `e_j` is locally constant on
  `X` (the paper's quasi-polynomial / residue-class dependence).
-/

namespace QPCF

open HahnSeries LaurentSeries GaussStructure
open scoped Classical

/-! ## The arithmetic Gauss map for arbitrary Laurent series -/

/-- The **arithmetic formal floor** on `Q((t))`, defined for all series: keep the
polynomial part (exponents `< 0`) and round the rational constant term to `⌊F.coeff 0⌋`.
In the rational-constant phase (`order ≥ 0`) it reduces to `C ⌊F.coeff 0⌋`. -/
noncomputable def afloorG (F : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (0 : ℤ) F + HahnSeries.C (⌊F.coeff 0⌋ : ℚ)

/-- The **arithmetic fractional part** `{F} = F - ⌊F⌋`. -/
noncomputable def afractG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - afloorG F

/-- The **arithmetic Gauss map** `G(F) = 1/{F}`, defined for all series. -/
noncomputable def agaussG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (afractG F)⁻¹

/-- The `j`-th arithmetic formal partial-quotient degree `e_j = deg af_j` (`= -order` of
the arithmetic floor of the `j`-th iterate; `0` when that floor is a constant). -/
noncomputable def edeg (f : ℚ⸨X⸩) (j : ℕ) : ℕ :=
  (- (afloorG (agaussG^[j] f)).order).toNat

/-- Partial sums `∑_{j<K} e_j` of the degree function. -/
noncomputable def edegSum (f : ℚ⸨X⸩) (K : ℕ) : ℕ := ∑ j ∈ Finset.range K, edeg f j

/-! ## Bridging to the rational-constant-phase arithmetic Gauss map of `Lemma51` -/

theorem truncLT0_eq_zero_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    HahnSeries.truncLT (0 : ℤ) F = 0 := by
      ext; simp [truncLT];
      exact fun hx => HahnSeries.coeff_eq_zero_of_lt_order ( lt_of_lt_of_le hx h )

theorem afloorG_eq_C_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    afloorG F = HahnSeries.C (⌊F.coeff 0⌋ : ℚ) := by
      unfold afloorG;
      rw [ truncLT0_eq_zero_of_order_nonneg h, zero_add ]

theorem afractG_eq_afract_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    afractG F = afract F := by
      unfold QPCF.afractG QPCF.afract;
      rw [ afloorG_eq_C_of_order_nonneg h ]

theorem agaussG_eq_agauss_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    agaussG F = agauss F := by
      convert congr_arg _ ( afractG_eq_afract_of_order_nonneg h ) using 1

/-
The fractional part is the inverse of the Gauss image (both are `0` when `{F} = 0`).
-/
theorem afractG_eq_inv_agaussG (F : ℚ⸨X⸩) : afractG F = (agaussG F)⁻¹ := by
  rw [ show agaussG F = ( afractG F ) ⁻¹ from rfl, inv_inv ]

theorem afloorG_add_afractG (F : ℚ⸨X⸩) : afloorG F + afractG F = F := by
  simp [afractG]

/-! ## Rationality is inherited backwards through the arithmetic Gauss map -/

/-
The arithmetic floor is a rational function (a Laurent polynomial plus a constant).
-/
theorem isRat_afloorG (F : ℚ⸨X⸩) : IsRat (afloorG F) := by
  convert IsRat.add ?_ ?_ using 1;
  · convert isRat_of_support_finite _;
    convert Set.Finite.subset ( Set.finite_Icc ( F.order ) 0 ) _;
    intro x hx; simp_all +decide [ HahnSeries.order_le_of_coeff_ne_zero ] ;
    linarith;
  · convert isRat_single 0 ( ⌊F.coeff 0⌋ : ℚ ) using 1

/-
If `G(F)` is rational then so is `F` (`F = ⌊F⌋ + {F}` and `{F} = G(F)⁻¹`).
-/
theorem isRat_of_agaussG {F : ℚ⸨X⸩} (h : IsRat (agaussG F)) : IsRat F := by
  rw [ show F = afloorG F + afractG F from ?_ ];
  · convert IsRat.add ( isRat_afloorG F ) ( IsRat.inv h ) using 1;
    rw [ afractG_eq_inv_agaussG ];
  · exact (afloorG_add_afractG F).symm

/-
Rationality of any iterate of the arithmetic Gauss map forces rationality of `f`.
-/
theorem isRat_of_agaussG_iterate : ∀ (j : ℕ) {f : ℚ⸨X⸩},
    IsRat (agaussG^[j] f) → IsRat f := by
      intro j f; induction' j with j ih generalizing f <;> simp_all +decide [ Function.iterate_succ_apply' ] ;
      exact fun h => ih <| isRat_of_agaussG h

/-! ## The degree function and negative order -/

/-
On the rational-constant phase the arithmetic floor is a constant, so degree `0`.
-/
theorem afloorG_order_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    (afloorG F).order = 0 := by
      by_contra h_contra;
      obtain ⟨q, hq⟩ : ∃ q : ℚ, afloorG F = HahnSeries.C q := by
        exact ⟨ _, afloorG_eq_C_of_order_nonneg h ⟩;
      grind +suggestions

/-
On the negative-order phase the arithmetic floor keeps the leading (most-negative)
term, so its order equals that of `F`.
-/
theorem afloorG_order_of_order_neg {F : ℚ⸨X⸩} (h : F.order < 0) :
    (afloorG F).order = F.order := by
      by_contra h_contra;
      convert h_contra <| le_antisymm _ _;
      · apply HahnSeries.order_le_of_coeff_ne_zero;
        simp_all +decide [ afloorG ];
        erw [ HahnSeries.coeff_single ] ; aesop;
      · rw [ HahnSeries.le_order_iff_forall ];
        · intro j hj;
          unfold afloorG;
          rw [ HahnSeries.coeff_add, HahnSeries.coeff_truncLT ];
          grind +suggestions;
        · intro H; simp_all +decide [ afloorG ] ;
          replace H := congr_arg ( fun f => f.coeff ( F.order ) ) H ; simp_all +decide [ HahnSeries.coeff_truncLT ];
          rw [ show ( ⌊F.coeff 0⌋ : LaurentSeries ℚ ).coeff ( order F ) = 0 from _ ] at H;
          · simp_all +decide;
          · erw [ HahnSeries.coeff_single ] ; aesop

/-
**A partial quotient has positive degree iff the corresponding iterate has negative
`t`-adic order.**
-/
theorem edeg_pos_iff {f : ℚ⸨X⸩} {j : ℕ} :
    0 < edeg f j ↔ (agaussG^[j] f).order < 0 := by
      unfold edeg; by_cases h : 0 ≤ ( agaussG^[j] f ).order <;> simp_all +decide [ afloorG_order_of_order_neg, afloorG_order_of_order_nonneg ] ;

/-! ## Lemma 5.1 without the (unused) positivity hypothesis -/

/-
**Lemma 5.1 (run bound), positivity-free restatement.**  From any rational-constant
phase with nonzero tail, finitely many Gauss steps reach a negative-order iterate.
-/
theorem lemma_5_1' {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, (agauss^[L] F).order < 0 := by
      obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, (∀ j < L₁, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) ∧ Int.fract (ratGauss^[L₁] (F.coeff 0)) = 0 := by
        exact ⟨ Nat.find ( ratGauss_exhausts ( F.coeff 0 ) ), fun j hj => Nat.find_min ( ratGauss_exhausts ( F.coeff 0 ) ) hj, Nat.find_spec ( ratGauss_exhausts ( F.coeff 0 ) ) ⟩;
      use L₁ + 1;
      have := agauss_iterate_invariant hord htail L₁ hL₁.1; simp_all +decide [ Function.iterate_succ_apply' ] ;
      apply agauss_terminal this.1 this.2.1; aesop;

/-
**Matching the two Gauss maps along a run that stays in the rational-constant phase.**
If every iterate from index `N` on has nonnegative order, then from `N` on the general
arithmetic Gauss map `agaussG` agrees with the rational-constant-phase map `agauss`.
-/
theorem agaussG_iterate_eq_agauss {f : ℚ⸨X⸩} {N : ℕ}
    (hge : ∀ j, N ≤ j → 0 ≤ (agaussG^[j] f).order) :
    ∀ L : ℕ, agaussG^[N + L] f = agauss^[L] (agaussG^[N] f) := by
      intro L
      induction' L with L ih;
      · rfl;
      · rw [ Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply' ];
        rw [ ← ih, agaussG_eq_agauss_of_order_nonneg ( hge _ ( Nat.le_add_right _ _ ) ) ]

/-! ## Lemma 5.2 (pointwise degree growth) -/

/-
**The run bound ⇒ infinitely many positive-degree partial quotients.**  For an
irrational `f`, there are arbitrarily large depths `j` with `e_j > 0`.
-/
theorem edeg_infinitely_pos {f : ℚ⸨X⸩} (hf : ¬ IsRat f) :
    ∀ N : ℕ, ∃ j, N ≤ j ∧ 0 < edeg f j := by
      contrapose! hf with h;
      -- By definition of `edeg`, if `edeg f j ≤ 0` for all `j ≥ N`, then `(agaussG^[j] f).order ≥ 0` for all `j ≥ N`.
      obtain ⟨N, hN⟩ := h
      have hge : ∀ j, N ≤ j → 0 ≤ (agaussG^[j] f).order := by
        intro j hj; specialize hN j hj; contrapose! hN; simp_all +decide [ edeg ] ;
        rw [ afloorG_order_of_order_neg ] <;> aesop;
      by_cases htail : (agaussG^[N] f - HahnSeries.C ((agaussG^[N] f).coeff 0)) = 0;
      · refine' isRat_of_agaussG_iterate N _;
        rw [ sub_eq_zero.mp htail ];
        convert isRat_single 0 ( ( agaussG^[N] f |> HahnSeries.coeff ) 0 ) using 1;
      · obtain ⟨ L, hL ⟩ := lemma_5_1' ( hge N le_rfl ) htail;
        have := agaussG_iterate_eq_agauss hge L;
        grind

/-- **Lemma 5.2 (Pointwise degree growth).**  For an irrational `f ∈ Q((t))`, the total
degree `∑_{j<K} e_j` of the first `K` formal partial quotients exceeds every bound. -/
theorem lemma_5_2 {f : ℚ⸨X⸩} (hf : ¬ IsRat f) :
    ∀ M : ℕ, ∃ K : ℕ, M < edegSum f K :=
  partialSum_tendsto_of_infinitely_pos (edeg f) (edeg_infinitely_pos hf)

/-! ## Lemma 5.3 / Corollary 5.4 (uniform degree growth) -/

theorem edegSum_mono (f : ℚ⸨X⸩) : Monotone (edegSum f) := by
  exact fun a b hab => Finset.sum_le_sum_of_subset ( Finset.range_mono hab )

/-
Local constancy of the partial sums follows from local constancy of each `e_j`.
-/
theorem edegSum_isLocallyConstant {X : Type*} [TopologicalSpace X]
    (F : X → ℚ⸨X⸩) (hlc : ∀ j, IsLocallyConstant (fun x => edeg (F x) j)) (K : ℕ) :
    IsLocallyConstant (fun x => edegSum (F x) K) := by
      induction' K with K ih;
      · exact IsLocallyConstant.const 0;
      · convert ih.add ( hlc K ) using 1;
        exact funext fun x => Finset.sum_range_succ _ _

/-
**Lemma 5.3 (Uniform degree growth).**  Over a compact parameter space `X`, if every
`F x` is irrational and each degree function `x ↦ e_j(F x)` is locally constant (the
paper's quasi-polynomial / residue-class dependence over `Ẑ`), then the degree growth is
uniform: for every `M` a single depth `K` works for all `x`.
-/
theorem lemma_5_3 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → ℚ⸨X⸩) (hirr : ∀ x, ¬ IsRat (F x))
    (hlc : ∀ j, IsLocallyConstant (fun x => edeg (F x) j)) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < edegSum (F x) K := by
      have := @uniform_of_pointwise X;
      contrapose! this;
      refine' ⟨ inferInstance, inferInstance, fun K x => edegSum ( F x ) K, _, _, _, _ ⟩ <;> simp_all +decide [ Monotone ];
      · exact fun x a b hab => Finset.sum_le_sum_of_subset ( Finset.range_mono hab );
      · intro K M; specialize hlc; have := edegSum_isLocallyConstant F hlc K; simp_all +decide [ IsLocallyConstant ] ;
        exact this _;
      · exact fun x M => lemma_5_2 ( hirr x ) M

/-
**Corollary 5.4 (Uniform simultaneous degree growth for two families).**
-/
theorem corollary_5_4 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F G : X → ℚ⸨X⸩) (hF : ∀ x, ¬ IsRat (F x)) (hG : ∀ x, ¬ IsRat (G x))
    (hlcF : ∀ j, IsLocallyConstant (fun x => edeg (F x) j))
    (hlcG : ∀ j, IsLocallyConstant (fun x => edeg (G x) j)) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < edegSum (F x) K ∧ M < edegSum (G x) K := by
      intro M;
      have := lemma_5_3 F hF hlcF M; ( have := lemma_5_3 G hG hlcG M; (
      obtain ⟨ K₁, hK₁ ⟩ := ‹∃ K, ∀ x, M < edegSum ( F x ) K›; obtain ⟨ K₂, hK₂ ⟩ := ‹∃ K, ∀ x, M < edegSum ( G x ) K›; use Max.max K₁ K₂; intro x; exact ⟨ lt_of_lt_of_le ( hK₁ x ) ( edegSum_mono ( F x ) ( le_max_left _ _ ) ), lt_of_lt_of_le ( hK₂ x ) ( edegSum_mono ( G x ) ( le_max_right _ _ ) ) ⟩ ; ) )

end QPCF