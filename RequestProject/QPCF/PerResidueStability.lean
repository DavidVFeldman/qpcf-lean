import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.GoverningFamily
import RequestProject.QPCF.QuasiPoly
import RequestProject.QPCF.OrderedFloor
import RequestProject.QPCF.OrderedDegreeGrowth
import RequestProject.QPCF.FormalStabilityI
import RequestProject.QPCF.LaurentRational
import RequestProject.QPCF.BinomialSeries
import RequestProject.QPCF.BinomialGoverns
import RequestProject.QPCF.Section7Corrected

/-!
# SPEC — Per-residue ordered stability and unconditional Theorem 7.1

**Status: COMPLETE.  All proof obligations `O1`–`O12` (and their supporting lemmas) are
discharged with no `sorry`/`admit`; this file is part of the verified build (imported by
`RequestProject.Main`).**

This file states the *strongest true* forms of Theorem 3.6(i) and Theorem 7.1:

* the **branch Gauss tower** `btower` — the paper's Definition 2.4 / Construction 2.5
  made honest: the formal floor is taken *per residue class*, with the fractional
  constant of the polynomial part (Lemma 2.2) and the sign correction (Corollary 2.3)
  both branch-indexed.  This is the object the paper's single-series `ogaussG` cannot
  represent (the formal partial quotients are genuine period-`>1` quasi-polynomials);

* **`per_residue_stability`** (Theorem 3.6′): for `a` governed by an irrational `L`,
  the real partial quotients along a residue class eventually equal the branch formal
  floor values.  Replaces the unsatisfiable `hint` of `full_stability_i` by the
  *provable* per-class integrality `bfloorVal_intVal` (O3);

* **`btower_order_infinitely_neg`** (Lemma 5.2′, per branch): every branch tower of an
  irrational series has infinitely many pole depths.  The existing
  `ogaussG_order_infinitely_neg` is the trivial-branch case;

* **`collective_unboundedness_ratPow_unconditional`** (Theorem 7.1, final form): no
  `htend`, no `hstab` — the hypotheses of `collective_unboundedness_ratPow_corrected`
  are discharged via the limit-point (branch) route, which needs only *per-branch*
  degree growth, not the unproved all-classes-uniform divergence.

## Architecture (what reuses what)

The error-budget analysis is **not** redone.  The chain is:

  `Governs L a`
    ──(O6: relativize `formal_stability_i_governs` to a class)──▶
  `realPQ m (a n) = ⌊realGaussIter m (pval L K n)⌋` on the class, given class-nondegeneracy
    ──(O5: branch nondegeneracy, from O4 branch positivity)──▶  hypothesis discharged
    ──(O7: tracking identity `⌊realGaussIter m (pval L K n)⌋ = bfloorVal (btower m)`)──▶
  `per_residue_stability` (O8)
    ──(O9: pole depths diverge along the class; O10: branch degree growth;
       O11: pigeonhole branch through `S`)──▶
  `collective_unboundedness_ratPow_unconditional` (O12).
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-! ## §A.  Rational Poincaré values and the per-class floor data -/

/-- ℚ-valued Poincaré truncation (the ℚ-lift of `pval`). -/
noncomputable def pvalQ (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) : ℚ :=
  ∑ᶠ (k : ℤ) (_ : k ≤ N), f.coeff k * (n : ℚ) ^ (-k)

/-
**O1.**  `pvalQ` casts to `pval`.  (Finite sum, coefficientwise; routine.)
-/
theorem pvalQ_cast (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    ((pvalQ f N n : ℚ) : ℝ) = pval f N n := by
  unfold QPCF.pvalQ QPCF.pval;
  erw [ finsum_eq_sum_of_support_subset ];
  case s => exact Finset.Icc f.order N;
  · rw [ eq_comm, finsum_eq_sum_of_support_subset ];
    rw [ Rat.cast_sum ];
    congr! 1;
    · by_cases h : ‹ℤ› ≤ N <;> aesop;
    · intro k hk; by_cases hk' : k ≤ N <;> simp_all +decide [ Function.support ] ;
      exact le_of_not_gt fun h => hk.1 <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order h ] ;
  · intro k hk; contrapose! hk; simp_all +decide [ Function.support ] ;
    by_cases h : k ≤ N <;> simp_all +decide [ HahnSeries.coeff ];
    · exact Or.inl <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; exact lt_of_not_ge fun hk' => by linarith [ hk hk' ] ;
    · simp +decide [ h.not_ge ]

/-- `D` is a *floor period* of `F`: the fractional part of the polynomial-part value
`pvalQ F 0 n` is constant on residue classes mod `D` (paper Lemma 2.2). -/
def IsFloorPeriod (F : ℚ⸨X⸩) (D : ℕ) : Prop :=
  0 < D ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≡ n [MOD D] →
    Int.fract (pvalQ F 0 m) = Int.fract (pvalQ F 0 n)

/-
The polynomial-part value `pvalQ F 0 n` is, as a function of `n`, the evaluation of a
fixed rational polynomial (finitely many nonzero coefficients of `F` at exponents `≤ 0`).
-/
theorem exists_poly_pvalQ_zero (F : ℚ⸨X⸩) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, pvalQ F 0 n = P.eval (n : ℚ) := by
  use ∑ k ∈ Finset.Icc F.order 0, Polynomial.C (F.coeff k) * Polynomial.X ^ (-k).toNat;
  intro n
  simp [pvalQ];
  rw [ finsum_eq_sum_of_support_subset ];
  case s => exact Finset.Icc ( order F ) 0;
  · simp +decide [ Polynomial.eval_finset_sum ];
    refine' Finset.sum_congr rfl fun x hx => _;
    cases x <;> aesop;
  · intro k hk; simp_all +decide [ Function.support ] ;
    by_cases hk' : k ≤ 0 <;> simp_all +decide [ HahnSeries.order_le_of_coeff_ne_zero ]

/-- **O2.**  Every Laurent series has a floor period (paper Lemma 2.2).
Proof route: the polynomial part is a finite ℚ-linear combination of powers; take `D` =
lcm of coefficient denominators and apply `fract_poly_periodic` (already proved in
`QuasiPoly.lean`).  Also record divisibility stability: any multiple of a floor period
is a floor period (needed for the refining schedule). -/
theorem isFloorPeriod_exists (F : ℚ⸨X⸩) : ∃ D : ℕ, IsFloorPeriod F D := by
  obtain ⟨P, hP⟩ := exists_poly_pvalQ_zero F
  obtain ⟨D, hD_pos, hD⟩ := fract_poly_periodic P
  exact ⟨D, hD_pos, fun m n _ _ hmn => by rw [hP m, hP n]; exact hD m n hmn⟩

theorem IsFloorPeriod.of_dvd {F : ℚ⸨X⸩} {D D' : ℕ} (h : IsFloorPeriod F D)
    (hD' : 0 < D') (hdvd : D ∣ D') : IsFloorPeriod F D' := by
  exact ⟨ hD', fun m n hm hn hmn => h.2 m n hm hn <| hmn.of_dvd hdvd ⟩

/-- The branch fractional constant `ρ_r` of `F` on the class `r mod D`
(evaluated at the representative `r % D + D ≥ 1`). -/
noncomputable def bconst (F : ℚ⸨X⸩) (D r : ℕ) : ℚ :=
  Int.fract (pvalQ F 0 (r % D + D))

/-- The branch sign-correction predicate (Corollary 2.3, second bullet, per class):
the polynomial part is integer-valued on the class (`ρ_r = 0`) and the strictly
positive-exponent tail has negative leading coefficient. -/
def bcorr (F : ℚ⸨X⸩) (D r : ℕ) : Prop :=
  bconst F D r = 0 ∧ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0

noncomputable instance (F : ℚ⸨X⸩) (D r : ℕ) : Decidable (bcorr F D r) :=
  Classical.dec _

/-- The **branch fractional part**: what remains of `F` after subtracting the branch
floor.  `= (positive tail) + C (ρ_r + [correction])`.  Branch analog of `ofractG`;
reduces to it when `D = 1` and the polynomial part is integral. -/
noncomputable def bfract (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ :=
  (F - HahnSeries.truncLT (1 : ℤ) F) +
    HahnSeries.C (bconst F D r + if bcorr F D r then 1 else 0)

/-- The **branch Gauss map** `G_r(F) = 1/{F}_r`. -/
noncomputable def bgauss (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ := (bfract F D r)⁻¹

/-- The branch formal floor **value** at `n` (a rational; integer on the class by O3). -/
noncomputable def bfloorVal (F : ℚ⸨X⸩) (D r n : ℕ) : ℚ :=
  pvalQ F 0 n - bconst F D r - (if bcorr F D r then 1 else 0)

/-
**O3 (the `hint` replacement — per-class integrality).**  On its residue class, the
branch floor value is an integer.  This is exactly paper Lemma 2.2 + Corollary 2.3 per
class, and is the *provable* statement that replaces the unsatisfiable global `hint` of
`full_stability_i`.  Proof route: `IsFloorPeriod` gives `Int.fract (pvalQ F 0 n) =
bconst F D r` on the class; subtracting it (and the 0/1 correction) lands in ℤ.
-/
theorem bfloorVal_intVal {F : ℚ⸨X⸩} {D : ℕ} (hper : IsFloorPeriod F D) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hclass : n ≡ r [MOD D]) :
    ∃ z : ℤ, bfloorVal F D r n = (z : ℚ) := by
  obtain ⟨ P, hP ⟩ := exists_poly_pvalQ_zero F;
  -- By definition of $bconst$, we know that $Int.fract (P.eval (n : ℚ)) = bconst F D r$.
  have h_fract_eq : Int.fract (P.eval (n : ℚ)) = bconst F D r := by
    convert hper.2 n ( r % D + D ) hn ( by linarith [ Nat.zero_le ( r % D ), hper.1 ] ) _ using 1;
    · rw [ hP ];
    · simp_all +decide [ Nat.ModEq ];
  unfold bfloorVal;
  split_ifs <;> [ exact ⟨ ⌊P.eval ( n : ℚ ) ⌋ - 1, by push_cast; linarith [ Int.fract_add_floor ( P.eval ( n : ℚ ) ), hP n ] ⟩ ; exact ⟨ ⌊P.eval ( n : ℚ ) ⌋, by linarith [ Int.fract_add_floor ( P.eval ( n : ℚ ) ), hP n ] ⟩ ]

/-- The "rational offset" by which `bfract F D r` differs from `F`:
`bfract F D r = F - boffset F D r`, and `boffset` is a rational function. -/
noncomputable def boffset (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (1 : ℤ) F - HahnSeries.C (bconst F D r + if bcorr F D r then 1 else 0)

theorem bfract_eq_sub (F : ℚ⸨X⸩) (D r : ℕ) : bfract F D r = F - boffset F D r := by
  unfold bfract boffset; ring

theorem isRat_boffset (F : ℚ⸨X⸩) (D r : ℕ) : IsRat (boffset F D r) := by
  unfold boffset;
  have h_truncLT : IsRat (HahnSeries.truncLT (1 : ℤ) F) := by
    apply_rules [ isRat_of_support_finite ];
    refine' Set.Finite.subset ( Set.finite_Icc ( F.order ) 0 ) _;
    intro k hk; simp_all +decide [ HahnSeries.coeff_truncLT ] ;
    exact ⟨ HahnSeries.order_le_of_coeff_ne_zero hk.2, by linarith ⟩;
  convert QPCF.IsRat.add h_truncLT ( QPCF.IsRat.neg ( QPCF.isRat_single 0 ( bconst F _ r + if bcorr F _ r then 1 else 0 ) ) ) using 1;
  rw [ sub_eq_add_neg ];
  congr! 1

/-
**O4 (branch positivity / non-degeneracy, formal side).**  For irrational `F`, the
branch fractional part is nonzero, supported in exponents `≥ 0`, and has **positive**
leading coefficient.  Branch analog of `ofractG_order_nonneg` +
`ofractG_leadingCoeff_pos`; same case analysis (`ρ_r > 0`: constant leads; `ρ_r = 0`,
tail-positive: tail leads; `ρ_r = 0`, tail-negative: the correction constant `1` leads).
Irrationality of `F` rules out `bfract = 0` since the positive tail of an irrational
series is nonzero.
-/
theorem bfract_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    bfract F D r ≠ 0 := by
  intro h_zero
  have h_eq : F = boffset F D r := by
    exact eq_of_sub_eq_zero ( bfract_eq_sub F D r ▸ h_zero );
  exact hF <| h_eq ▸ isRat_boffset F D r

theorem bfract_order_nonneg (F : ℚ⸨X⸩) (D r : ℕ) : 0 ≤ (bfract F D r).order := by
  by_contra h;
  -- By definition of $bfract$, we know that its coefficients at negative indices are zero.
  have h_coeff_zero : ∀ (i : ℤ), i < 0 → (bfract F D r).coeff i = 0 := by
    intros i hi; simp +decide [ bfract, hi ] ;
    rw [ if_pos ( by linarith ) ] ; ring;
    erw [ HahnSeries.coeff_single ] ; aesop;
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i < 0 ∧ (bfract F D r).coeff i ≠ 0 := by
    grind +suggestions;
  exact hi.2 ( h_coeff_zero i hi.1 )

/-
For irrational `F`, the strictly-positive-exponent tail is nonzero.
-/
theorem bfract_tail_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) :
    F - HahnSeries.truncLT (1 : ℤ) F ≠ 0 := by
  contrapose! hF;
  -- Apply the lemma that states if the support of an element is finite, then it is rational.
  apply isRat_of_support_finite;
  rw [ sub_eq_zero ] at hF;
  convert Set.Finite.subset ( Set.finite_Icc F.order 0 ) _;
  intro k hk; rw [ hF ] at hk; simp +decide [ truncLT ] at hk ⊢;
  exact ⟨ HahnSeries.order_le_of_coeff_ne_zero hk.2, by linarith ⟩

/-
The coefficient of `bfract` at exponent `0` is the branch constant `+` correction.
-/
theorem bfract_coeff_zero (F : ℚ⸨X⸩) (D r : ℕ) :
    (bfract F D r).coeff 0 = bconst F D r + (if bcorr F D r then 1 else 0) := by
  unfold bfract bconst bcorr;
  unfold bconst; simp +decide [ HahnSeries.coeff_truncLT ] ;
  split_ifs <;> simp +decide [ *, HahnSeries.coeff_one, HahnSeries.coeff_single ];
  erw [ HahnSeries.coeff_single ] ; aesop

theorem bfract_leadingCoeff_pos {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    0 < (bfract F D r).leadingCoeff := by
  by_cases hcase : bconst F D r + (if bcorr F D r then 1 else 0) ≠ 0;
  · have h_order : (bfract F D r).order = 0 := by
      apply le_antisymm;
      · apply HahnSeries.order_le_of_coeff_ne_zero;
        rw [ bfract_coeff_zero ] ; aesop;
      · exact bfract_order_nonneg F D r;
    have h_leadingCoeff : (bfract F D r).leadingCoeff = (bfract F D r).coeff 0 := by
      grind +suggestions;
    rw [ h_leadingCoeff, bfract_coeff_zero ];
    exact lt_of_le_of_ne ( add_nonneg ( Int.fract_nonneg _ ) ( by split_ifs <;> norm_num ) ) ( Ne.symm hcase );
  · have h_bfract_eq_tail : bfract F D r = F - HahnSeries.truncLT (1 : ℤ) F := by
      simp_all +decide [ bfract, boffset ];
    have h_leadingCoeff_pos : 0 ≤ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff := by
      contrapose! hcase; simp_all +decide [ bcorr ] ;
      split_ifs <;> simp_all +decide [ bconst ];
    exact h_bfract_eq_tail ▸ lt_of_le_of_ne h_leadingCoeff_pos ( Ne.symm <| by simpa [ h_bfract_eq_tail ] using bfract_ne_zero hF D r )

/-
`1 - bfract` is supported on nonnegative exponents (analog of
`oneSub_ofractG_order_nonneg`).
-/
theorem oneSub_bfract_order_nonneg (F : ℚ⸨X⸩) (D r : ℕ) :
    0 ≤ ((1 : ℚ⸨X⸩) - bfract F D r).order := by
  by_contra h_neg_order;
  -- Since $order (1 - bfract F D r) < 0$, there exists some $i < 0$ such that $(1 - bfract F D r).coeff i ≠ 0$.
  obtain ⟨i, hi_neg, hi_coeff⟩ : ∃ i : ℤ, i < 0 ∧ (1 - bfract F D r).coeff i ≠ 0 := by
    by_contra h_contra;
    exact h_neg_order <| le_of_not_gt fun h => h_contra <| by have := HahnSeries.coeff_order_ne_zero ( show ( 1 - bfract F D r ) ≠ 0 from fun h' => by simp_all +decide ) ; aesop;
  rw [ HahnSeries.coeff_sub, HahnSeries.coeff_one ] at hi_coeff;
  exact hi_coeff <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_lt_of_le hi_neg <| bfract_order_nonneg F D r ] ; split_ifs <;> norm_num ; linarith;

/-
`1 - bfract` has positive leading coefficient: the branch fractional part is `< 1` in
the `t`-infinitesimal ordering (analog of `oneSub_ofractG_leadingCoeff_pos`).
-/
theorem oneSub_bfract_leadingCoeff_pos {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    0 < ((1 : ℚ⸨X⸩) - bfract F D r).leadingCoeff := by
  by_cases h_bcorr : bcorr F D r;
  · -- In this case, `bcorr F D r` is true, so `bconst F D r = 0` and `P.leadingCoeff < 0`.
    have h_bconst_zero : bconst F D r = 0 := by
      exact h_bcorr.1
    have h_P_neg : (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0 := by
      exact h_bcorr.2;
    have h_oneSub_bfract_eq_neg_P : 1 - bfract F D r = -(F - HahnSeries.truncLT (1 : ℤ) F) := by
      unfold bfract; aesop;
    rw [ h_oneSub_bfract_eq_neg_P, HahnSeries.leadingCoeff_neg ] ; linarith!;
  · -- Since $bcorr F D r$ is false, $bfract F D r$ has a positive leading coefficient.
    have h_leadingCoeff_pos : 0 < (1 - bfract F D r).coeff 0 := by
      simp_all +decide [ bfract, bconst ];
      erw [ HahnSeries.coeff_single ] ; norm_num;
      exact Int.fract_lt_one _;
    have h_order_zero : (1 - bfract F D r).order = 0 := by
      refine' le_antisymm _ _;
      · contrapose! h_leadingCoeff_pos;
        rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
      · convert oneSub_bfract_order_nonneg F D r using 1;
    grind +suggestions

theorem oneSub_bfract_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    (1 : ℚ⸨X⸩) - bfract F D r ≠ 0 := by
  intro h
  have := oneSub_bfract_leadingCoeff_pos hF D r
  rw [h] at this; simp at this

/-
**Quantitative two-sided non-degeneracy of the branch fractional value.**
For irrational `F`, at a truncation order `K` above the relevant `t`-adic orders, the
Poincaré value `pval (bfract F D r) K n` is pinched into `(0,1)` by a fixed negative power
of `n` (analog of `pval_ofractG_mem_Ioo`, quantitative form).
-/
theorem bfract_pval_nondeg {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) (K : ℤ)
    (hK1 : (bfract F D r).order ≤ K) (hK2 : ((1 : ℚ⸨X⸩) - bfract F D r).order ≤ K) :
    ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ pval (bfract F D r) K n ∧
        pval (bfract F D r) K n ≤ 1 - c / (n : ℝ) ^ M := by
  obtain ⟨o1, ho1⟩ : ∃ o1 : ℕ, (bfract F D r).order = o1 := by
    exact ⟨ Int.toNat ( order ( bfract F D r ) ), by rw [ Int.toNat_of_nonneg ( bfract_order_nonneg F D r ) ] ⟩
  obtain ⟨o2, ho2⟩ : ∃ o2 : ℕ, ((1 : ℚ⸨X⸩) - bfract F D r).order = o2 := by
    exact ⟨ Int.toNat ( order ( 1 - bfract F D r ) ), by rw [ Int.toNat_of_nonneg ( oneSub_bfract_order_nonneg F D r ) ] ⟩;
  -- By `pval_mul_pow_tendsto`, we have `pval (bfract F D r) K n * n^o1 → L1` and `pval (1 - bfract F D r) K n * n^o2 → L2`.
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ, 0 < L1 ∧ Filter.Tendsto (fun n : ℕ => pval (bfract F D r) K n * (n : ℝ) ^ o1) Filter.atTop (nhds L1) := by
    have := @pval_mul_pow_tendsto;
    have := bfract_leadingCoeff_pos hF D r; simp_all +decide [ HahnSeries.leadingCoeff_eq ] ;
    rename_i h; specialize h ( bfract F D r ) o1 K ho1 hK1; aesop;
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ, 0 < L2 ∧ Filter.Tendsto (fun n : ℕ => pval (1 - bfract F D r) K n * (n : ℝ) ^ o2) Filter.atTop (nhds L2) := by
    have := pval_mul_pow_tendsto (1 - bfract F D r) o2 K (by
    exact ho2) (by
    exact ho2 ▸ hK2);
    refine' ⟨ _, _, this ⟩;
    have := oneSub_bfract_leadingCoeff_pos hF D r; simp_all +decide [ HahnSeries.leadingCoeff_eq ] ;
  -- By `pval_add` and `pval_neg`, we have `pval (1 - bfract F D r) K n = 1 - pval (bfract F D r) K n`.
  have h_pval_sub : ∀ n : ℕ, 1 ≤ n → pval (1 - bfract F D r) K n = 1 - pval (bfract F D r) K n := by
    intros n hn
    have h_pval_sub : pval (1 - bfract F D r) K n = pval 1 K n - pval (bfract F D r) K n := by
      convert pval_add 1 ( -bfract F D r ) K n using 1 ; ring;
      rw [ show pval ( -bfract F D r ) K n = -pval ( bfract F D r ) K n from ?_ ] ; ring;
      convert pval_neg ( bfract F D r ) K n using 1;
    rw [ h_pval_sub, pval_one ];
    · linarith [ bfract_order_nonneg F D r ];
    · linarith;
  -- Choose $c$ and $M$ such that $c/n^M \leq L1/2n^{o1}$ and $c/n^M \leq L2/2n^{o2}$.
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, c / (n : ℝ) ^ (max o1 o2) ≤ L1 / 2 / (n : ℝ) ^ o1 ∧ c / (n : ℝ) ^ (max o1 o2) ≤ L2 / 2 / (n : ℝ) ^ o2 := by
    refine' ⟨ Min.min ( L1 / 2 ) ( L2 / 2 ), _, _ ⟩ <;> norm_num [ hL1.1, hL2.1 ];
    refine' ⟨ 1, fun n hn => ⟨ _, _ ⟩ ⟩ <;> gcongr <;> norm_num [ hn ]; all_goals linarith;
  refine' ⟨ c, max o1 o2, hc_pos, _ ⟩;
  filter_upwards [ hc, hL1.2.eventually ( lt_mem_nhds <| half_lt_self hL1.1 ), hL2.2.eventually ( lt_mem_nhds <| half_lt_self hL2.1 ), Filter.eventually_ge_atTop 1 ] with n hn hn1 hn2 hn3;
  simp_all +decide [ div_le_iff₀, pow_pos ];
  constructor <;> nlinarith [ show ( n : ℝ ) ^ o1 > 0 by positivity, show ( n : ℝ ) ^ o2 > 0 by positivity, mul_div_cancel₀ ( L1 / 2 ) ( by positivity : ( n : ℝ ) ^ o1 ≠ 0 ), mul_div_cancel₀ ( L2 / 2 ) ( by positivity : ( n : ℝ ) ^ o2 ≠ 0 ) ]

/-
**`K`-uniform quantitative non-degeneracy**: the witnesses `c, M` do not depend on the
truncation order `K` (they are determined by the leading coefficients and orders of
`bfract`), so the pinch holds for every sufficiently large `K` with the *same* `c, M`.
-/
theorem bfract_pval_nondeg_unif {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ K : ℤ, (bfract F D r).order ≤ K →
      ((1 : ℚ⸨X⸩) - bfract F D r).order ≤ K → ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M ≤ pval (bfract F D r) K n ∧
          pval (bfract F D r) K n ≤ 1 - c / (n : ℝ) ^ M := by
  -- Set `o1`, `o2`, `L1`, `L2` using `bfract/std Laurent properties (rat验证不扩散于K). Then `intro K`, conclude as in `bfract_pval_nondeg`. Use the same witnesses `c:=min(L1/2,L2/2)`, `M:=max(o1,o2)`.
  obtain ⟨o1, o2, L1, L2, hL1, hL2, ho1, ho2⟩ : ∃ o1 o2 : ℕ, ∃ L1 L2 : ℚ,
      0 < L1 ∧ 0 < L2 ∧
      (bfract F D r).order = o1 ∧
      ((1 : ℚ⸨X⸩) - bfract F D r).order = o2 ∧
      (bfract F D r).leadingCoeff = L1 ∧
      ((1 : ℚ⸨X⸩) - bfract F D r).leadingCoeff = L2 := by
        refine' ⟨ _, _, _, _, _, _, eq_comm.mp ( Int.toNat_of_nonneg <| bfract_order_nonneg F D r ), eq_comm.mp ( Int.toNat_of_nonneg <| oneSub_bfract_order_nonneg F D r ), rfl, rfl ⟩;
        · exact bfract_leadingCoeff_pos hF D r;
        · exact QPCF.oneSub_bfract_leadingCoeff_pos hF D r;
  refine' ⟨ Min.min ( L1 / 2 ) ( L2 / 2 ), Max.max o1 o2, _, _ ⟩ <;> norm_num [ ho1, ho2 ];
  · exact ⟨ hL1, hL2 ⟩;
  · intro K hK1 hK2
    obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, ∀ b : ℕ, a1 ≤ b → pval (bfract F D r) K b * (b : ℝ) ^ o1 ≥ (L1 / 2) := by
      have h_lim : Filter.Tendsto (fun n : ℕ => pval (bfract F D r) K n * (n : ℝ) ^ o1) Filter.atTop (nhds (L1)) := by
        have hcoeff : (bfract F D r).coeff (o1 : ℤ) = L1 := by
          rw [← ho1, ← HahnSeries.leadingCoeff_eq]; exact ho2.2.1
        have htend := pval_mul_pow_tendsto (bfract F D r) o1 K ho1 (ho1 ▸ hK1)
        rw [hcoeff] at htend
        exact htend
      exact Filter.eventually_atTop.mp ( h_lim.eventually ( le_mem_nhds <| half_lt_self <| by positivity ) ) |> fun ⟨ a1, ha1 ⟩ => ⟨ a1, fun n hn => ha1 n hn ⟩
    obtain ⟨a2, ha2⟩ : ∃ a2 : ℕ, ∀ b : ℕ, a2 ≤ b → pval (1 - bfract F D r) K b * (b : ℝ) ^ o2 ≥ (L2 / 2) := by
      have := pval_mul_pow_tendsto (1 - bfract F D r) o2 K (by
      exact ho2.1) hK2
      generalize_proofs at *; (
      have := this.eventually ( le_mem_nhds <| show ( ( 1 - bfract F D r ).coeff ↑o2 : ℝ ) > L2 / 2 from ?_ ) ; ( rcases Filter.eventually_atTop.mp this with ⟨ a2, ha2 ⟩ ; exact ⟨ a2, fun n hn => ha2 n hn ⟩ ; );
      have h_coeff : (1 - bfract F D r).coeff o2 = L2 := by
        rw [← ho2.1, ← HahnSeries.leadingCoeff_eq]; exact ho2.2.2
      generalize_proofs at *; (
      exact h_coeff.symm ▸ by norm_num; linarith [ ( by norm_cast : ( 0 : ℝ ) < L2 ) ] ;))
    use max a1 a2 + 1
    intro b hb
    have h1 : pval (bfract F D r) K b ≥ (L1 / 2) / (b : ℝ) ^ o1 := by
      exact div_le_iff₀ ( pow_pos ( Nat.cast_pos.mpr ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) ) _ ) |>.2 ( ha1 b ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) )
    have h2 : pval (bfract F D r) K b ≤ 1 - (L2 / 2) / (b : ℝ) ^ o2 := by
      have h2 : pval (1 - bfract F D r) K b = 1 - pval (bfract F D r) K b := by
        convert QPCF.pval_add ( 1 : ℚ⸨X⸩ ) ( -bfract F D r ) K b using 1 ; norm_num [ QPCF.pval ] ; ring;
        rw [ pval_neg ];
        rw [ pval_one ] ; ring;
        · linarith;
        · linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ];
      rw [ sub_div', le_div_iff₀ ] <;> nlinarith [ ha2 b ( by linarith [ le_max_right a1 a2 ] ), show ( b : ℝ ) ^ o2 > 0 by exact pow_pos ( Nat.cast_pos.mpr ( by linarith [ le_max_right a1 a2 ] ) ) _ ]
    exact ⟨by
    refine le_trans ?_ h1;
    gcongr <;> norm_num;
    · exact_mod_cast pow_pos ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) _;
    · linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ], by
      refine le_trans h2 ?_;
      gcongr;
      · exact_mod_cast pow_pos ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) _;
      · exact min_le_right _ _;
      · exact_mod_cast by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ;
      · exact le_max_right _ _⟩

/-
Branch Gauss preserves irrationality: `bfract` differs from `F` by an element of
`ℚ(t)` (a Laurent *polynomial* plus a constant), and inversion preserves irrationality.
Mirrors `isRat_of_ogaussG`.
-/
theorem bgauss_not_isRat {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    ¬ IsRat (bgauss F D r) := by
  intro h;
  apply hF;
  convert IsRat.add ( IsRat.inv h ) ( isRat_boffset F D r ) using 1;
  simp +decide [ bgauss, bfract_eq_sub ]

/-
For a series with nonnegative `t`-adic order, the polynomial-part value `pvalQ F 0 n`
is just the constant term `F.coeff 0` (no negative-exponent contributions).
-/
theorem pvalQ_zero_of_order_nonneg (F : ℚ⸨X⸩) (h : 0 ≤ F.order) (n : ℕ) :
    pvalQ F 0 n = F.coeff 0 := by
  unfold pvalQ;
  rw [ finsum_eq_single ];
  case a => exact 0;
  · norm_num;
  · intro x hx; by_cases hx' : x ≤ 0 <;> simp +decide [ hx', HahnSeries.coeff_eq_zero_of_lt_order, h ] ;
    exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_lt_of_le ( lt_of_le_of_ne hx' hx ) h

/-
**Key reduction for degree growth.**  For a series of nonnegative order, the branch
fractional part coincides with the ordered fractional part `ofractG` (independently of the
residue data `D, r`): the branch constant is `Int.fract (F.coeff 0)` and the branch
correction is `ocorr F`.
-/
theorem bfract_eq_ofractG_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) (D r : ℕ) :
    bfract F D r = ofractG F := by
  unfold bfract ofractG;
  -- Since `0 ≤ F.order`, `truncLT (0:ℤ) F = 0` and `truncLT (1:ℤ) F = HahnSeries.C (F.coeff 0)`.
  have h_truncLT0 : (HahnSeries.truncLT (0 : ℤ) F) = 0 := by
    ext k
    rw [HahnSeries.coeff_truncLT, HahnSeries.coeff_zero]
    split_ifs with hk
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk h)
    · rfl
  have h_truncLT1 : (HahnSeries.truncLT (1 : ℤ) F) = HahnSeries.C (F.coeff 0) := by
    ext k;
    by_cases hk : k = 0 <;> simp_all +decide [ truncLT ];
    · erw [ HahnSeries.coeff_single ] ; aesop;
    · split_ifs <;> simp_all +decide [ funext_iff, HahnSeries.coeff ];
      · convert h_truncLT0 k ( lt_of_le_of_ne ( by linarith ) hk ) using 1;
        erw [ HahnSeries.coeff_single ] ; aesop;
      · erw [ HahnSeries.coeff_single ] ; aesop;
  -- Substitute `h_truncLT0` and `h_truncLT1` into the definitions of `bconst` and `bcorr`.
  have h_bconst : bconst F D r = Int.fract (F.coeff 0) := by
    exact pvalQ_zero_of_order_nonneg F h ( r % D + D ) ▸ rfl
  have h_bcorr : bcorr F D r ↔ ocorr F := by
    unfold bcorr ocorr; simp +decide [ h_bconst, h_truncLT1 ] ;
    exact fun _ => ⟨ fun h => by linarith [ Int.fract_add_floor ( F.coeff 0 ) ], fun h => by linarith [ Int.fract_add_floor ( F.coeff 0 ) ] ⟩;
  unfold ofloorG;
  rw [ h_truncLT0, h_truncLT1, h_bconst, if_congr h_bcorr rfl rfl ] ; ring;
  rw [ Int.fract ] ; ring;
  grind

theorem bgauss_eq_ogaussG_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) (D r : ℕ) :
    bgauss F D r = ogaussG F := by
  rw [bgauss, ogaussG, bfract_eq_ofractG_of_order_nonneg h]

/-
`pval_inv_mul_sub` without the `1 ≤ s` restriction (allows `s = 0`).
-/
theorem pval_inv_mul_sub_gen (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s : ℕ) (hsK : s ≤ K)
    (hord : h.order = (s : ℤ)) :
    BigOpow (fun n => pval (h⁻¹) (K : ℤ) n * pval h (K : ℤ) n - 1) (-((K : ℤ) - s + 1)) := by
  have h_inv_mul_cancel : ∀ᶠ n in atTop, pval (h⁻¹ * h) ((K : ℤ) - s) n = 1 := by
    rw [ inv_mul_cancel₀ hh ];
    refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩;
    convert pval_one _ _ _ _; all_goals linarith;
  have h_mul_sub : BigOpow (fun n => pval (h⁻¹) K n * pval h K n - pval (h⁻¹ * h) ((K : ℤ) - s) n) (-(↑K - ↑s + 1)) := by
    apply QPCF.pval_mul_sub_bigOpow;
    · linarith;
    · rw [ order_laurent_inv ] ; aesop;
      assumption;
    · linarith;
  obtain ⟨ C, hC ⟩ := h_mul_sub;
  exact ⟨ C, by filter_upwards [ hC, h_inv_mul_cancel ] with n hn hn' using by simpa [ hn' ] using hn ⟩

/-
`pval_inv_approx` without the `1 ≤ s` restriction (allows `s = 0`).
-/
theorem pval_inv_approx_gen (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s M' : ℕ) (c : ℝ) (hc : 0 < c)
    (hsK : s ≤ K) (hbud : M' + s ≤ K + 1) (hord : h.order = (s : ℤ))
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M' ≤ pval h (K : ℤ) n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |pval (h⁻¹) (K : ℤ) n - (pval h (K : ℤ) n)⁻¹| ≤ C / (n : ℝ) ^ (K - s + 1 - M') := by
  -- Use pval_inv_mul_sub_gen to bound the difference.
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, |pval h⁻¹ K n * pval h K n - 1| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) := by
    convert pval_inv_mul_sub_gen h hh K s hsK hord using 1;
  -- Use hlow to bound the denominator.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |pval h⁻¹ K n - (pval h K n)⁻¹| ≤ C * (n : ℝ) ^ (-(K - s + 1 : ℤ)) / (c / (n : ℝ) ^ M') := by
    use C';
    filter_upwards [ hlow, hC', Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
    rw [ abs_le ] at *;
    field_simp at *;
    constructor <;> nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity, show ( 0 : ℝ ) < pval h ( K : ℤ ) n by nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity ], mul_div_cancel₀ 1 ( show ( pval h ( K : ℤ ) n : ℝ ) ≠ 0 by nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity ] ) ];
  refine' ⟨ |C| / c, _, _ ⟩ <;> norm_num at *;
  · positivity;
  · obtain ⟨ a, ha ⟩ := hC; use a + 1; intros n hn; convert le_trans ( ha n ( by linarith ) ) _ using 1; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_add₀, zpow_sub₀, hc.ne' ] ;
    convert mul_le_mul_of_nonneg_right ( le_abs_self C ) ( show 0 ≤ c⁻¹ * ( n ^ ( K - s + 1 - M' ) : ℝ ) ⁻¹ by positivity ) using 1 ; group;
    rw [ show ( -1 + ( s - K : ℤ ) ) = - ( 1 + ( K - s ) ) by ring, show ( - ( 1 + ( K - s ) - M' : ℕ ) : ℤ ) = - ( 1 + ( K - s ) ) + M' by omega ] ; norm_num [ zpow_add₀, show n ≠ 0 by linarith ] ; ring;

/-! ## §B.  The branch tower

A **branch datum** is a refining modulus schedule `Ds` together with a coherent residue
thread `b`; the tower iterates the branch Gauss map along it.  (A coherent thread is the
elementary presentation of a point of `Ẑ`; no profinite machinery is needed.) -/

/-- The **branch Gauss tower**: depth-`m` iterate of the branch Gauss map along a
modulus schedule `Ds` and residue thread `b`.  This is the paper's Construction 2.5
made honest: at depth `m` the floor is taken on the class `b m mod Ds m`. -/
noncomputable def btower (L : ℚ⸨X⸩) (Ds b : ℕ → ℕ) : ℕ → ℚ⸨X⸩
  | 0 => L
  | (m + 1) => bgauss (btower L Ds b m) (Ds m) (b m)

/-- A **branch datum** for `L`: a refining modulus schedule, a coherent residue thread
(the elementary presentation of a point of `Ẑ`), and per-depth floor periods for the
tower.  Existence, adapted to any infinite set, is O11 (`exists_adapted_branch`). -/
structure BranchDatum (L : ℚ⸨X⸩) where
  Ds : ℕ → ℕ
  b : ℕ → ℕ
  hDpos : ∀ m, 0 < Ds m
  hdvd : ∀ m, Ds m ∣ Ds (m + 1)
  hcoh : ∀ m, b (m + 1) ≡ b m [MOD Ds m]
  hper : ∀ m, IsFloorPeriod (btower L Ds b m) (Ds m)

/-
Poincaré value of a series with a genuine pole (negative order) and positive leading
coefficient tends to `+∞`.
-/
theorem pval_tendsto_atTop (g : ℚ⸨X⸩) (K : ℤ) (hne : g ≠ 0) (hord : g.order < 0)
    (hK : g.order ≤ K) (hlead : 0 < g.leadingCoeff) :
    Filter.Tendsto (fun n : ℕ => pval g K n) atTop atTop := by
  -- Let `s : ℕ :=j (-g.order).toNat`, so `g.order = -(s:ℤ)` and `1 ≤ s` (since `g.order < 0`).
  set s := (-g.order).toNat with hs_def
  have hs_pos : 1 ≤ s := by
    grind
  have hord_s : g.order = -(s : ℤ) := by
    grind +splitImp;
  -- Claim: `Tendsto (fun n => pval g K n * (n:ℝ)^(-(s:ℤ))) atTop (nhds (g.coeff (-(s:ℤ))))`.
  have h_tendsto : Filter.Tendsto (fun n : ℕ => pval g K n * (n : ℝ) ^ (-(s : ℤ))) Filter.atTop (nhds (g.coeff (-(s : ℤ)))) := by
    have h_tendsto : ∀ k ∈ Finset.Icc g.order K, k ≠ g.order → Filter.Tendsto (fun n : ℕ => (g.coeff k : ℝ) * (n : ℝ) ^ (-k - s : ℤ)) Filter.atTop (nhds 0) := by
      intros k hk hk_ne
      have h_exp : -k - s < 0 := by
        cases lt_or_gt_of_ne hk_ne <;> linarith [ Finset.mem_Icc.mp hk ];
      convert tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero h_exp |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2 ; norm_num;
      all_goals infer_instance;
    have h_tendsto_sum : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc g.order K, (g.coeff k : ℝ) * (n : ℝ) ^ (-k - s : ℤ)) Filter.atTop (nhds (∑ k ∈ Finset.Icc g.order K, if k = g.order then (g.coeff (-(s : ℤ)) : ℝ) else 0)) := by
      refine' tendsto_finset_sum _ _;
      intro k hk; split_ifs <;> simp_all +singlePass ;
    convert h_tendsto_sum.congr' _ using 2;
    · simp +decide [ Finset.sum_ite, hord_s ];
      exact fun h => False.elim <| h.not_ge <| by linarith;
    · filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn;
      rw [ pval_eq_finset_sum ];
      rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_congr rfl fun _ _ => by rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring;
  -- Then `pval g K n = (pval g K n * (n:ℝ)^(-(s:ℤ))) * (n:ℝ)^(s:ℤ)`.
  have h_eq : ∀ n : ℕ, n > 0 → pval g K n = (pval g K n * (n : ℝ) ^ (-(s : ℤ))) * (n : ℝ) ^ (s : ℤ) := by
    intro n hn; norm_num [ mul_assoc, zpow_neg, hn.ne' ] ;
  -- Since `g.coeff (-(s:ℤ)) = g.leadingCoeff > 0`, the first factor tends to a positive limit.
  have h_pos : 0 < g.coeff (-(s : ℤ)) := by
    grind +suggestions;
  rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ h_eq n hn ] ) ];
  apply Filter.Tendsto.pos_mul_atTop;
  exacts [ show 0 < ( g.coeff ( -s : ℤ ) : ℝ ) by exact_mod_cast h_pos, h_tendsto, by exact Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ]

/-! ## Filter-relativized stability chain (for O6)

The stability chain of `FormalStabilityI.lean` is stated over `atTop`.  For the
class-restricted bridge O6 we need the same statements over an arbitrary subfilter
`l ≤ atTop` (concretely `atTop ⊓ 𝓟 S`).  The proofs are the `atTop` proofs with every
internal `∀ᶠ … in atTop` fact pushed to `l` via `hl.eventually`. -/

theorem floor_stability_on (l : Filter ℕ) (hl : l ≤ atTop) (x y : ℕ → ℝ) (N M : ℕ)
    (c C : ℝ) (hc : 0 < c) (hMN : M < N)
    (hclose : ∀ᶠ n : ℕ in l, |x n - y n| ≤ C / (n : ℝ) ^ N)
    (hdist : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M ≤ Int.fract (y n) ∧ Int.fract (y n) ≤ 1 - c / (n : ℝ) ^ M) :
    ∀ᶠ n : ℕ in l, ⌊x n⌋ = ⌊y n⌋ := by
  -- By assumption, $C/(n:ℝ)^N < c/(n:ℝ)^M$ for $n$ large (apply `Filter.Tendsto` then `filter_upwards`).
  have h_bound : ∀ᶠ n in atTop, C / (n : ℝ) ^ N < c / (n : ℝ) ^ M := by
    have h_bound : Filter.Tendsto (fun n : ℝ => C / n ^ N / (c / n ^ M)) Filter.atTop (nhds 0) := by
      -- We can simplify the expression inside the limit.
      suffices h_simp : Filter.Tendsto (fun n : ℝ => C * n ^ (M - N : ℤ) / c) Filter.atTop (nhds 0) by
        refine h_simp.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_sub₀, hn.ne' ] );
      simpa using Filter.Tendsto.div_const ( tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero ( by linarith : ( M : ℤ ) - N < 0 ) ) ) c;
    filter_upwards [ h_bound.eventually ( gt_mem_nhds zero_lt_one ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by rw [ div_lt_one ( by positivity ) ] at hn; linarith;
  filter_upwards [ hclose, hdist, hl ( h_bound.natCast_atTop ) ] with n hn hn' hn'' ; rw [ Int.floor_eq_iff ] ; constructor <;> linarith [ abs_le.mp hn, Int.fract_add_floor ( y n ), Int.fract_nonneg ( y n ), Int.fract_lt_one ( y n ), hn'.1, hn'.2 ]

theorem inversion_stability_on (l : Filter ℕ) (hl : l ≤ atTop) (x A : ℕ → ℝ)
    (a b : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hne : ∀ᶠ n : ℕ in l, A n ≠ 0)
    (hclose : ∀ᶠ n : ℕ in l, |x n - A n| ≤ C / (n : ℝ) ^ a)
    (hlow : ∀ᶠ n : ℕ in l, c / (n : ℝ) ^ b ≤ |A n|)
    (hab : 2 * b < a) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ᶠ n : ℕ in l, |1 / x n - 1 / A n| ≤ C' * (n : ℝ) ^ (2 * b - a : ℤ) := by
  -- Choose $C' = 2C/c^2$.
  use 2 * C / c ^ 2;
  refine' ⟨ by positivity, _ ⟩;
  -- Choose $N$ such that for all $n \geq N$, $C / n^a \leq (c / 2) / n^b$.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, C / (n : ℝ) ^ a ≤ (c / 2) / (n : ℝ) ^ b := by
    have h_eventually : Filter.Tendsto (fun n : ℕ => C / (n : ℝ) ^ a / ((c / 2) / (n : ℝ) ^ b)) Filter.atTop (nhds 0) := by
      field_simp;
      -- Simplify the expression inside the limit.
      suffices h_simp : Filter.Tendsto (fun n : ℕ => (C * 2 / c) * (n : ℝ) ^ (b - a : ℝ)) Filter.atTop (nhds 0) by
        refine h_simp.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ Real.rpow_sub ( by positivity ) ] ; norm_cast ; ring );
      simpa using tendsto_const_nhds.mul ( tendsto_rpow_neg_atTop ( by linarith [ ( by norm_cast : ( 2 : ℝ ) * b < a ) ] : 0 < ( a : ℝ ) - b ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop );
    have := h_eventually.eventually ( gt_mem_nhds zero_lt_one );
    rw [ Filter.eventually_atTop ] at this; rcases this with ⟨ N, hN ⟩ ; exact ⟨ N + 1, fun n hn => by have := hN n ( by linarith ) ; rw [ div_lt_one ( by exact div_pos ( by positivity ) ( by norm_cast; exact pow_pos ( by linarith ) _ ) ) ] at this; linarith ⟩ ;
  filter_upwards [ hne, hclose, hlow, hl ( Filter.eventually_ge_atTop N ), hl ( Filter.eventually_gt_atTop 0 ) ] with n hn hn' hn'' hn''' hn'''';
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|1/x n - 1/A n|$.
  have h_bound : |1 / x n - 1 / A n| ≤ |x n - A n| / (|A n| * |x n|) := by
    by_cases h : x n = 0 <;> simp_all +decide [ abs_div, abs_mul, div_sub_div ];
    · grind +revert;
    · rw [ inv_sub_inv, abs_div ] <;> try positivity;
      rw [ abs_sub_comm, abs_mul, mul_comm ];
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|x n|$.
  have h_bound_x : |x n| ≥ c / (2 * (n : ℝ) ^ b) := by
    have h_bound_x : |x n| ≥ |A n| - |x n - A n| := by
      cases abs_cases ( x n - A n ) <;> cases abs_cases ( x n ) <;> cases abs_cases ( A n ) <;> linarith;
    ring_nf at *; linarith [ hN n hn''' ] ;
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|1/x n - 1/A n|$.
  have h_bound_final : |1 / x n - 1 / A n| ≤ (C / (n : ℝ) ^ a) / ((c / (n : ℝ) ^ b) * (c / (2 * (n : ℝ) ^ b))) := by
    refine le_trans h_bound ?_;
    gcongr;
  convert h_bound_final using 1 ; norm_num [ zpow_sub₀, hn'''' |> ne_of_gt ] ; ring;
  norm_cast ; norm_num ; ring

theorem bridge_step_on (l : Filter ℕ) (hl : l ≤ atTop) (r A : ℕ → ℝ) (N M : ℕ)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (h2 : 2 * M < N)
    (hclose : ∀ᶠ n : ℕ in l, |r n - A n| ≤ C / (n : ℝ) ^ N)
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M ≤ Int.fract (A n) ∧ Int.fract (A n) ≤ 1 - c / (n : ℝ) ^ M) :
    (∀ᶠ n : ℕ in l, ⌊r n⌋ = ⌊A n⌋) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l,
        |(Int.fract (r n))⁻¹ - (Int.fract (A n))⁻¹| ≤ C' / (n : ℝ) ^ (N - 2 * M) := by
  have := @inversion_stability_on l hl;
  refine' ⟨ _, _ ⟩;
  · apply floor_stability_on l hl r A N M c C hc (by linarith) hclose hnondeg;
  · convert this ( fun n => Int.fract ( r n ) ) ( fun n => Int.fract ( A n ) ) ( N : ℕ ) ( M : ℕ ) c C hc hC _ _ _ h2 using 1;
    · ext; simp +decide [ div_eq_mul_inv, zpow_sub₀, show N ≥ 2 * M by linarith ] ;
      intro _; congr! 2; rw [ ← zpow_natCast, ← zpow_neg ] ; rw [ Nat.cast_sub ( by linarith ) ] ; ring;
      norm_cast;
    · filter_upwards [ hnondeg, hl ( Filter.eventually_gt_atTop 0 ) ] with n hn hn' using ne_of_gt ( lt_of_lt_of_le ( by positivity ) hn.1 );
    · filter_upwards [ hclose, hnondeg, hl ( Filter.eventually_gt_atTop 0 ), floor_stability_on l hl r A N M c C hc ( by linarith ) hclose hnondeg ] with n hn hn' hn'' hn''';
      convert hn using 1;
      rw [ Int.fract, Int.fract, hn''' ] ; ring;
    · filter_upwards [ hnondeg ] with n hn using le_trans hn.1 ( le_abs_self _ )

theorem formal_stability_i_err_on (l : Filter ℕ) (hl : l ≤ atTop) (a A0 : ℕ → ℝ)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in l, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l,
      |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ C' / (n : ℝ) ^ Nsched m := by
  intro m hm
  induction' m with m ih;
  · exact ⟨ C, hC, hclose0 ⟩;
  · obtain ⟨ C', hC', hC'' ⟩ := ih ( Nat.le_of_succ_le hm );
    obtain ⟨ C'', hC'', hC''' ⟩ := bridge_step_on l hl ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c C' hc hC' ( by linarith [ hbud m ( Nat.le_of_succ_le hm ) ] ) hC'' ( hnondeg m ( Nat.le_of_succ_le hm ) );
    refine' ⟨ hC'', hC'''.1, _ ⟩;
    filter_upwards [ hC'''.2, show ∀ᶠ n in l, 1 ≤ n from by
                                exact hl ( Filter.eventually_ge_atTop 1 ) ] with n hn hn';
    refine' le_trans _ ( hn.trans _ );
    · rw [ realGaussIter_succ_fract, realGaussIter_succ_fract ];
    · gcongr;
      · linarith;
      · norm_cast;
      · exact le_tsub_of_add_le_left ( by linarith [ hsched m ( Nat.lt_of_succ_le hm ) ] )

theorem formal_stability_i_on (l : Filter ℕ) (hl : l ≤ atTop) (a A0 : ℕ → ℝ)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in l, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in l, realPQ m (a n) = (⌊realGaussIter m (A0 n)⌋ : ℝ) := by
  intro m hm;
  obtain ⟨Cm, hCm, herr⟩ := formal_stability_i_err_on l hl a A0 D M Nsched c C hc hC hbud hsched hclose0 hnondeg m hm;
  convert bridge_step_on l hl ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c Cm hc hCm ( hbud m hm ) herr ( hnondeg m hm ) |> And.left using 1;
  ext n; simp +decide [ realPQ ] ;

namespace BranchDatum

variable {L : ℚ⸨X⸩} (β : BranchDatum L)

/-- The tower of a branch datum. -/
noncomputable def tower (m : ℕ) : ℚ⸨X⸩ := btower L β.Ds β.b m

/-
Tower irrationality (from `bgauss_not_isRat` by induction).
-/
theorem tower_not_isRat (hL : ¬ IsRat L) (m : ℕ) : ¬ IsRat (β.tower m) := by
  -- We proceed by induction on `m`.
  induction' m with m ih;
  · exact hL;
  · exact bgauss_not_isRat ih _ _

/-- Depth `m` is a **pole depth**: the depth-`m` branch formal partial quotient has
positive degree. -/
def PoleDepth (m : ℕ) : Prop := (β.tower m).order < 0

/-! ### Branch tracking infrastructure -/

/-- The branch formal fractional part at depth `m`. -/
noncomputable def bfr (m : ℕ) : ℚ⸨X⸩ := bfract (β.tower m) (β.Ds m) (β.b m)

/-- The branch formal floor (as a Laurent series) at depth `m`. -/
noncomputable def bfl (m : ℕ) : ℚ⸨X⸩ := boffset (β.tower m) (β.Ds m) (β.b m)

theorem tower_succ_bfr (m : ℕ) : β.tower (m + 1) = (β.bfr m)⁻¹ := rfl

theorem tower_eq_bfl_add_bfr (m : ℕ) : β.tower m = β.bfl m + β.bfr m := by
  rw [bfl, bfr, bfract_eq_sub]; ring

theorem pval_tower_split (m : ℕ) (K : ℤ) (n : ℕ) :
    pval (β.tower m) K n = pval (β.bfl m) K n + pval (β.bfr m) K n := by
  rw [← pval_add, ← tower_eq_bfl_add_bfr]

/-
Divisibility of the moduli schedule: `Ds m ∣ Ds J` for `m ≤ J`.
-/
theorem Ds_dvd_of_le {m J : ℕ} (hm : m ≤ J) : β.Ds m ∣ β.Ds J := by
  induction' hm with J hJ ih;
  · norm_num;
  · exact dvd_trans ih ( β.hdvd J )

/-
The level-`J` class is contained in the level-`m` class for `m ≤ J`.
-/
theorem class_subset {m J : ℕ} (hm : m ≤ J) {n : ℕ} (h : n ≡ β.b J [MOD β.Ds J]) :
    n ≡ β.b m [MOD β.Ds m] := by
  refine' h.of_dvd ( β.Ds_dvd_of_le hm ) |> Nat.ModEq.trans <| _;
  have h_ind : ∀ k, m ≤ k → k ≤ J → β.b k ≡ β.b m [MOD β.Ds m] := by
    intro k hk₁ hk₂; induction hk₁ <;> simp_all +decide [ Nat.ModEq ] ;
    rename_i k hk₁ hk₂;
    exact Eq.trans ( Nat.ModEq.of_dvd ( β.Ds_dvd_of_le hk₁ ) ( β.hcoh k ) ) ( by solve_by_elim [ Nat.le_of_lt ] );
  exact h_ind J hm le_rfl

/-
The Poincaré value of the branch floor series equals the branch floor value
`bfloorVal` (eventually, for `n ≥ 1`, any truncation order `K ≥ 0`).
-/
theorem pval_bfl_eq_bfloorVal (m : ℕ) (K : ℤ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, pval (β.bfl m) K n = (bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℝ) := by
  refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ; simp +decide [ bfl, boffset, bfloorVal ] ; ring;
  -- The pval of the constant term is just the constant itself.
  have h_const : ∀ (c : ℚ), pval (HahnSeries.C (c : ℚ)) K n = c := by
    intro c; exact (by
    convert pval_eq_finset_sum ( HahnSeries.C c ) K n using 1;
    rw [ Finset.sum_eq_single 0 ] <;> norm_num;
    · erw [ HahnSeries.coeff_single ] ; norm_num;
    · intro b hb₁ hb₂ hb₃; erw [ HahnSeries.coeff_single ] ; aesop;
    · grind +suggestions);
  have h_trunc : pval (truncLT (1 : ℤ) (β.tower m)) K n = pval (β.tower m) 0 n := by
    unfold pval; simp +decide [ Finset.sum_ite ] ;
    rw [ ← finsum_congr fun k => ?_ ];
    by_cases hk : k ≤ 0 <;> by_cases hk' : k ≤ K <;> simp +decide [ hk, hk' ];
    · grind;
    · linarith;
    · exact Or.inl fun h => False.elim <| hk <| by linarith;
  convert congr_arg₂ ( · + · ) h_trunc ( congr_arg Neg.neg ( h_const ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) ) using 1;
  · convert pval_add ( ( truncLT 1 ) ( β.tower m ) ) ( -C ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) K n using 1 ; norm_num [ pval_neg ];
    · rw [ sub_eq_add_neg ];
    · rw [ pval_neg ];
  · rw [ pvalQ_cast ] ; norm_num ; ring

/-
Branch floor value is integer on the level-`J` class, for `m ≤ J`.
-/
theorem bfl_pval_int_on_class {m J : ℕ} (hm : m ≤ J) (K : ℤ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
      ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, pval (β.bfl m) K n = bfloorVal (β.tower m) (β.Ds m) (β.b m) n := by
    exact Filter.eventually_atTop.mp ( pval_bfl_eq_bfloorVal β m K hK );
  filter_upwards [ Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1 ] with n hn₁ hn₂;
  intro hclass
  obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper m) (β.b m) hn₂ (class_subset β hm hclass);
  exact ⟨ z, mod_cast hN n hn₁ ▸ hz ▸ rfl ⟩

/-
Branch analog of `int_fract_pval_gaussIter`: on the class, the real fractional part of
the evaluated branch complete quotient equals the branch fractional value.
-/
theorem branch_int_fract (l : Filter ℕ) (hl : l ≤ atTop) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) K n) = pval (β.bfr m) K n := by
  filter_upwards [ ‹∀ᶠ n : ℕ in l, ∃ z : ℤ, pval ( β.bfl m ) K n = ( z : ℝ ) ›, ‹∀ᶠ n : ℕ in l, c / ( n : ℝ ) ^ M' ≤ pval ( β.bfr m ) K n ∧ pval ( β.bfr m ) K n ≤ 1 - c / ( n : ℝ ) ^ M' ›, hl ( Filter.eventually_gt_atTop 0 ) ] with n ⟨ z, hz ⟩ hnd hn ; simp_all +decide;
  rw [ pval_tower_split, hz, Int.fract_eq_iff ];
  exact ⟨ le_trans ( by positivity ) hnd.1, lt_of_le_of_lt hnd.2 ( sub_lt_self _ ( by positivity ) ), z, by ring ⟩

/-
Branch analog of `pval_dist_int`.
-/
theorem branch_dist_int (l : Filter ℕ) (hl : l ≤ atTop) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ Int.fract (pval (β.tower m) K n) ∧
        Int.fract (pval (β.tower m) K n) ≤ 1 - c / (n : ℝ) ^ M' := by
  filter_upwards [ branch_int_fract β l hl m K c hc M' ‹_› ‹_›, hnondeg ] with n hn hn' ; aesop

/-
**Branch commutation bridge** (branch analog of `real_tracks_formal`, over a subfilter
`l ≤ atTop`).  With `r n = pval L K n` the truncation itself, the real Gauss iteration
tracks the branch formal complete quotient `β.tower m`, with error `O(n^{-q m})`.
-/
theorem branch_track_err (l : Filter ℕ) (hl : l ≤ atTop)
    (K : ℕ) (D : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hne : ∀ m < D, β.bfr m ≠ 0)
    (hs : ∀ m < D, (β.bfr m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (β.bfr m) (K : ℤ) n ∧
        pval (β.bfr m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in l,
      |realGaussIter m (pval L (K : ℤ) n) - pval (β.tower m) (K : ℤ) n| ≤ C / (n : ℝ) ^ q m := by
  intro m hm;
  induction' m with m ih generalizing K c;
  · use 0; simp [realGaussIter];
    exact Filter.Eventually.of_forall fun n => sub_eq_zero_of_eq <| by rw [ show β.tower 0 = L from rfl ] ;
  · obtain ⟨ C, hC₀, hC ⟩ := ih K c hc hsK hqK ‹_› hnondeg ( Nat.le_of_succ_le hm );
    -- Apply the bridge step to get the bound for the next step.
    obtain ⟨C', hC'₀, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l, |(Int.fract (realGaussIter m (pval L K n)))⁻¹ - (Int.fract (pval (β.tower m) K n))⁻¹| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) := by
      apply bridge_step_on l hl (fun n => realGaussIter m (pval L K n)) (fun n => pval (β.tower m) K n) (q m) (M m) c C hc hC₀ (hq m (Nat.le_of_succ_le hm)) hC (by
      apply branch_dist_int;
      · assumption;
      · exact hc;
      · exact ‹∀ m ≤ D, ∀ᶠ n in l, ∃ z : ℤ, pval ( β.bfl m ) ( K : ℤ ) n = ( z : ℝ ) › m ( Nat.le_of_succ_le hm );
      · exact Filter.Eventually.filter_mono hl ( hnondeg m ( Nat.le_of_succ_le hm ) )) |>.2;
    obtain ⟨C'', hC''₀, hC''⟩ : ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ᶠ n : ℕ in atTop, |pval (β.tower (m + 1)) K n - (pval (β.bfr m) K n)⁻¹| ≤ C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
      convert pval_inv_approx_gen ( β.bfr m ) ( hne m ( Nat.lt_of_succ_le hm ) ) K ( s m ) ( M m ) c hc ( hsK m ( Nat.lt_of_succ_le hm ) ) ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ) ] ) ( hs m ( Nat.lt_of_succ_le hm ) ) ( hnondeg m ( Nat.le_of_succ_le hm ) |> Filter.Eventually.mono <| fun n hn => hn.1 ) using 1;
    have h_combined : ∀ᶠ n : ℕ in l, |realGaussIter (m + 1) (pval L K n) - pval (β.tower (m + 1)) K n| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) + C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
      have h_combined : ∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) K n) = pval (β.bfr m) K n := by
        apply branch_int_fract;
        exact hl;
        exact hc;
        grind;
        exact Filter.Eventually.filter_mono hl ( hnondeg m ( Nat.le_of_succ_le hm ) );
      filter_upwards [ hC', h_combined, hl hC'' ] with n hn hn' hn'' using by rw [ realGaussIter_succ_fract ] ; exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn, abs_le.mp hn'', show ( Int.fract ( pval ( β.tower m ) K n ) ) ⁻¹ = ( pval ( β.bfr m ) K n ) ⁻¹ from by rw [ hn' ] ], by linarith [ abs_le.mp hn, abs_le.mp hn'', show ( Int.fract ( pval ( β.tower m ) K n ) ) ⁻¹ = ( pval ( β.bfr m ) K n ) ⁻¹ from by rw [ hn' ] ] ⟩ ;
    refine' ⟨ C' + C'', add_nonneg hC'₀ hC''₀, h_combined.mp _ ⟩;
    filter_upwards [ hl ( Filter.eventually_gt_atTop 0 ) ] with n hn;
    rw [ add_div ];
    gcongr;
    · exact_mod_cast hn;
    · grind;
    · exact_mod_cast hn;
    · exact le_tsub_of_add_le_left ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ), Nat.sub_add_cancel ( show s m ≤ K from hsK m ( Nat.lt_of_succ_le hm ) ) ] )

/-
Packaged non-degeneracy for the branch tower up to depth `J`: a single constant `c`,
per-depth exponents `M` and orders `s`, and a threshold `K₀` bounding all relevant orders,
such that the branch fractional values are pinched into `(0,1)` for every `K ≥ K₀`.
-/
theorem branch_nondeg_unif_m (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (c : ℝ) (M s : ℕ → ℕ) (K₀ : ℕ), 0 < c ∧ (∀ m ≤ J, β.bfr m ≠ 0) ∧
      (∀ m ≤ J, (β.bfr m).order = (s m : ℤ)) ∧ (∀ m ≤ J, s m ≤ K₀) ∧
      (∀ m ≤ J, ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ (K₀ : ℤ)) ∧
      ∀ K : ℤ, (K₀ : ℤ) ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M m := by
  obtain ⟨c, M, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ m ≤ J, ∃ M_m : ℕ, ∀ K : ℤ, (β.bfr m).order ≤ K → ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ K → ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M_m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M_m := by
    have h_min : ∀ m ≤ J, ∃ c_m > 0, ∃ M_m : ℕ, ∀ K : ℤ, (β.bfr m).order ≤ K → ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ K → ∀ᶠ n : ℕ in atTop, c_m / (n : ℝ) ^ M_m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c_m / (n : ℝ) ^ M_m := by
      intro m hm; have := bfract_pval_nondeg_unif ( β.tower_not_isRat hL m ) ( β.Ds m ) ( β.b m ) ; aesop;
    choose! c hc M hM using h_min;
    -- Let $c$ be the minimum of the $c_m$ values.
    obtain ⟨c_min, hc_min⟩ : ∃ c_min > 0, ∀ m ≤ J, c_min ≤ c m := by
      have h_min : ∃ m ∈ Finset.range (J + 1), ∀ n ∈ Finset.range (J + 1), c m ≤ c n := by
        exact Finset.exists_min_image _ _ ⟨ _, Finset.mem_range.mpr ( Nat.succ_pos _ ) ⟩;
      exact ⟨ c h_min.choose, hc _ ( Finset.mem_range_succ_iff.mp h_min.choose_spec.1 ), fun m hm => h_min.choose_spec.2 _ ( Finset.mem_range_succ_iff.mpr hm ) ⟩;
    refine' ⟨ c_min, hc_min.1, fun m hm => ⟨ M m, fun K hK₁ hK₂ => _ ⟩ ⟩;
    filter_upwards [ hM m hm K hK₁ hK₂ ] with n hn using ⟨ by exact le_trans ( by gcongr ; linarith [ hc_min.2 m hm ] ) hn.1, by exact le_trans hn.2 ( by gcongr ; linarith [ hc_min.2 m hm ] ) ⟩;
  choose! M' hM' using hc;
  refine' ⟨ c, M', fun m => Int.toNat ( order ( β.bfr m ) ), ( Finset.sup ( Finset.range ( J + 1 ) ) fun m => max ( Int.toNat ( order ( β.bfr m ) ) ) ( Int.toNat ( order ( 1 - β.bfr m ) ) ) ), M, _, _, _, _, _ ⟩;
  · exact fun m hm => bfract_ne_zero ( β.tower_not_isRat hL m ) _ _;
  · exact fun m hm => Eq.symm ( Int.toNat_of_nonneg ( bfract_order_nonneg _ _ _ ) );
  · exact fun m hm => le_trans ( le_max_left _ _ ) ( Finset.le_sup ( f := fun m => max ( Int.toNat ( order ( β.bfr m ) ) ) ( Int.toNat ( order ( 1 - β.bfr m ) ) ) ) ( Finset.mem_range.mpr ( Nat.lt_succ_of_le hm ) ) );
  · intro m hm; refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup ( f := fun m => max ( order ( β.bfr m ) |> Int.toNat ) ( 1 - β.bfr m |> order |> Int.toNat ) ) <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm ) ; simp +decide [ Int.toNat_of_nonneg ] ;
  · intro K hK m hm; specialize hM' m hm K; simp_all +decide [ Finset.sup_le_iff ] ;
    refine' hM' _ _;
    · refine' le_trans _ hK;
      refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm );
      exact le_trans ( Int.self_le_toNat _ ) ( Int.ofNat_le.mpr ( le_max_left _ _ ) );
    · refine' le_trans _ hK;
      refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm );
      grind +qlia

/-
Packaged setup for O5/O7: uniform `M, c, K₀` such that, on the class, the branch
fractional value is pinched, the branch floor value is integral, and the real Gauss iterate
tracks the branch complete quotient with error `≤ C/n^(M m + 1)`.
-/
theorem branch_track_class (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧
      (∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        c / (n : ℝ) ^ M m ≤ pval (β.bfr m) (K : ℤ) n ∧
          pval (β.bfr m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) ∧
      (∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        ∃ z : ℤ, pval (β.bfl m) (K : ℤ) n = (z : ℝ)) ∧
      ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        n ≡ β.b J [MOD β.Ds J] →
          |realGaussIter m (pval L (K : ℤ) n) - pval (β.tower m) (K : ℤ) n|
            ≤ C / (n : ℝ) ^ (M m + 1) := by
  obtain ⟨c, M, s, K₀', hc, hne, hs, hsK0, hone, hnd⟩ := branch_nondeg_unif_m β hL J;
  refine' ⟨ M, c, K₀' + ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) ) + 1, hc, _, _, _ ⟩;
  · intro K hK m hm; specialize hnd K ( by linarith [ Nat.zero_le ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) ) ] ) m hm; exact hnd.mono fun n hn hn' => hn;
  · intro K hK m hm; have := bfl_pval_int_on_class β ( by linarith : m ≤ J ) ( K : ℤ ) ( by linarith ) ; aesop;
  · intro K hK m hm
    obtain ⟨C, hC⟩ := branch_track_err β (atTop ⊓ 𝓟 {n | n ≡ β.b J [MOD β.Ds J]}) (by
    exact inf_le_left) K J M s (fun m => (∑ i ∈ Finset.Icc m J, (2 * M i + s i)) + 1) c hc (fun m h => hne m h.le) (fun m h => hs m h.le) (fun m h => by
      linarith [ hsK0 m ( by linarith ), Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_range.mpr ( by linarith : m < J + 1 ) ) ]) (fun m h => by
      exact Nat.lt_succ_of_le ( Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, h ⟩ ) |> le_trans ( by linarith ) )) (fun m h => by
      simp +arith +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ];
      rw [ Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; norm_num) (fun m h => by
      have h_sum : ∑ i ∈ Finset.Icc (m + 1) J, (2 * M i + s i) + s m + M m ≤ ∑ i ∈ Finset.range (J + 1), (2 * M i + s i) := by
        erw [ Finset.sum_Ico_eq_sum_range ];
        rw [ ← Finset.sum_range_add_sum_Ico _ ( by linarith : m + 1 ≤ J + 1 ) ];
        rw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ add_comm, add_left_comm, add_assoc ];
        simp +arith +decide [ Finset.sum_range_succ ];
      grind) (fun m hm => by
      have := bfl_pval_int_on_class β hm ( K : ℤ ) ( by positivity ) ; simp_all +decide [ Filter.eventually_inf_principal ] ;) (fun m hm => by
      exact hnd K ( by linarith [ show ( K₀' : ℤ ) ≤ K by linarith [ show ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) : ℤ ) ≥ 0 by exact_mod_cast Nat.zero_le _ ] ] ) m hm) m hm;
    refine' ⟨ C, hC.1, _ ⟩;
    simp_all +decide [ Filter.eventually_inf_principal ];
    refine' ⟨ hC.2.choose, fun n hn hn' => le_trans ( hC.2.choose_spec n hn hn' ) _ ⟩;
    by_cases hn : n = 0 <;> simp_all +decide [ div_eq_mul_inv ];
    exact mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( mod_cast Nat.one_le_iff_ne_zero.mpr hn ) ( by linarith [ Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, hm ⟩ ) ] ) ) ) hC.1

/-
**Combined branch stability** (the heart of O5 + O7).  For every `K ≥ K₀` and depth
`m ≤ J`, eventually on the level-`J` class the floor of the real Gauss iterate equals the
branch floor value, and its fractional part is pinched into `(0,1)`.
-/
theorem branch_stab_all (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧ ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        (⌊realGaussIter m (pval L (K : ℤ) n)⌋ : ℝ)
            = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) ∧
          c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L (K : ℤ) n)) ∧
            Int.fract (realGaussIter m (pval L (K : ℤ) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
  revert J;
  intro J
  obtain ⟨M, c, K₀, hc, h_nondeg, h_floor_int, h_track⟩ := branch_track_class β hL J;
  refine' ⟨ M, c / 2, K₀, half_pos hc, _ ⟩;
  intro K hK m hm
  obtain ⟨C, hC₀, hC⟩ := h_track K hK m hm
  set l := atTop ⊓ 𝓟 {n | n ≡ β.b J [MOD β.Ds J]} with hl_def
  have hl : l ≤ atTop := by
    exact inf_le_left;
  obtain ⟨hdist, hfe, hfloor, hbfl⟩ : (∀ᶠ n : ℕ in l, c / (n : ℝ) ^ M m ≤ Int.fract (pval (β.tower m) (K : ℤ) n) ∧ Int.fract (pval (β.tower m) (K : ℤ) n) ≤ 1 - c / (n : ℝ) ^ M m) ∧ (∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) (K : ℤ) n) = pval (β.bfr m) (K : ℤ) n) ∧ (∀ᶠ n : ℕ in l, ⌊realGaussIter m (pval L (K : ℤ) n)⌋ = ⌊pval (β.tower m) (K : ℤ) n⌋) ∧ (∀ᶠ n : ℕ in l, pval (β.bfl m) (K : ℤ) n = (bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℝ)) := by
    refine' ⟨ _, _, _, _ ⟩;
    · apply branch_dist_int β l hl m (K : ℤ) c hc (M m) (by
      exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm )) (by
      exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm ));
    · apply branch_int_fract;
      exact hl;
      exact hc;
      exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm );
      exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm );
    · apply floor_stability_on l hl (fun n => realGaussIter m (pval L (K : ℤ) n)) (fun n => pval (β.tower m) (K : ℤ) n) (M m + 1) (M m) c C hc (Nat.lt_succ_self _);
      · exact Filter.eventually_inf_principal.mpr hC;
      · apply branch_dist_int β l hl m (K : ℤ) c hc (M m) (by
        exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm )) (by
        exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm ));
    · have := pval_bfl_eq_bfloorVal β m ( K : ℤ ) ( by positivity );
      exact Filter.eventually_inf_principal.mpr ( this.mono fun n hn hn' => hn );
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n ≡ β.b J [MOD β.Ds J] → C / (n : ℝ) ^ (M m + 1) ≤ (c / 2) / (n : ℝ) ^ M m := by
    use Nat.ceil (2 * C / c) + 1;
    intro n hn hn'; rw [ div_le_div_iff₀ ];
    · have := Nat.lt_of_ceil_lt hn;
      rw [ div_lt_iff₀ ] at this <;> first | positivity | ring_nf at * ; nlinarith [ pow_nonneg ( Nat.cast_nonneg n : ( 0 : ℝ ) ≤ n ) ( M m ) ] ;
    · exact_mod_cast pow_pos ( by linarith ) _;
    · exact_mod_cast pow_pos ( by linarith ) _;
  rw [ Filter.eventually_inf_principal ] at *;
  filter_upwards [ hdist, hfe, hfloor, hbfl, hC, Filter.eventually_ge_atTop N ] with n hn hn' hn'' hn''' hn'''' hn''''';
  intro hn''''''; specialize hn hn''''''; specialize hn' hn''''''; specialize hn'' hn''''''; specialize hn''' hn''''''; specialize hn'''' hn''''''; specialize hn''''' ; simp_all +decide [ abs_le ] ;
  rw [ Int.fract, hn'' ];
  rw [ Int.fract ] at hn';
  rw [ show pval ( β.tower m ) ( K : ℤ ) n = pval ( β.bfl m ) ( K : ℤ ) n + pval ( β.bfr m ) ( K : ℤ ) n from pval_tower_split β m ( K : ℤ ) n ] at *;
  grind

/-! ## §C.  The keystone: per-residue ordered stability (Theorem 3.6′) -/

/-- **O5 (branch non-degeneracy, real side; discharges `hnondeg`).**
Along the class, the fractional parts of the real Gauss iterates of the truncated
governing value are pinched away from `0` and `1` by a fixed negative power of `n`.
Proof route: at each depth `m ≤ J`, `realGaussIter m (pval L K n)` tracks
`bfloorVal + (value of bfract)`; `bfract` has positive leading coefficient (O4) and
finite order `s_m`, so its value on the class is `≍ n^{-s_m}` and `< 1 - c·n^{-M}`
(via `pval_pos_of_leadingCoeff_pos`-style bounds); pick `M m := s_m` and `K₀` from the
usual budget.  This is the branch analog of `NonDegeneracy.lean`, whose single-series
version is already proved for the ordered floor. -/
theorem branch_nondeg (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧
      ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L (K : ℤ) n)) ∧
          Int.fract (realGaussIter m (pval L (K : ℤ) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
  obtain ⟨M, c, K₀, hc, H⟩ := branch_stab_all β hL J
  exact ⟨M, c, K₀, hc, fun K hK m hm => (H K hK m hm).mono (fun n h hcl => (h hcl).2)⟩

/-
**O6 (class-restricted bridge).**  `formal_stability_i_governs`, relativized to a
residue class: same statement, with `Governs` weakened to `GovernsOn`, `hnondeg`
restricted to the class, and the conclusion holding eventually **on the class**.
Proof route: the existing proof relativizes verbatim — every `∀ᶠ n in atTop` becomes
`∀ᶠ n in atTop, n ∈ S → …` (i.e. `BigOpowOn`), and `Governs.toOn` supplies the
hypothesis.  No new analysis.
-/
theorem formal_stability_i_governs_on (S : Set ℕ)
    (a : ℕ → ℝ) (hgov : GovernsOn S L a)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧
        Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ᶠ n in atTop, n ∈ S → |a n - pval L ((Nsched 0 : ℤ) - 1) n| ≤ C₀ / (n : ℝ) ^ Nsched 0 := by
    convert hgov ( ( Nsched 0 : ℤ ) - 1 ) using 1;
    unfold BigOpowOn; aesop;
  have hC₂ : ∀ᶠ n : ℕ in atTop, n ∈ S → |a n - pval L (↑(Nsched 0) - 1) n| ≤ max C₀ 0 / (n : ℝ) ^ Nsched 0 := by
    filter_upwards [ hC₀ ] with n hn hn' using le_trans ( hn hn' ) ( by gcongr ; norm_num );
  have := formal_stability_i_on ( l := atTop ⊓ 𝓟 S ) ( inf_le_left ) a ( fun n => pval L ( ↑ ( Nsched 0 ) - 1 ) n ) D M Nsched c ( max C₀ 0 ) hc ( le_max_right _ _ ) hbud hsched ?_ ?_ <;> simp_all +decide [ Filter.eventually_inf_principal ]

/-- **O7 (the tracking identity — the genuinely new content).**  Along the class, the
floor of the `m`-th *real* Gauss iterate of the truncated governing value equals the
branch formal floor value, for every `m ≤ J` and all sufficiently large truncation `K`.

Proof route (induction on `m`, entirely finite-dimensional):
* base: `pval L K n = bfloorVal(L) + pval (bfract L) K' n + O(n^{-K})` on the class,
  by `pvalQ_cast`, O3 (the floor value is the integer), and O4/O5 (the fractional value
  lies in `(0,1)` at polynomial distance from the endpoints); `floor_stability`
  (Lemma 3.3, proved in `Stability.lean`) then pins the floor;
* step: one real Gauss iteration = drop the floor and invert; `inversion_stability`
  (Lemma 3.4, proved) transports the `O(n^{-·})` error; the branch tower performs the
  same two operations formally (`bfract`, `bgauss`), so the identity propagates with
  the standard budget bookkeeping (as in `bridge_step`, proved in
  `FormalStabilityI.lean`). -/
theorem branch_tracking (hL : ¬ IsRat L) (J : ℕ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        (⌊realGaussIter m (pval L (K : ℤ) n)⌋ : ℝ)
          = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨M, c, K₀, hc, H⟩ := branch_stab_all β hL J
  exact ⟨K₀, fun K hK m hm => (H K hK m hm).mono (fun n h hcl => (h hcl).1)⟩

/-
**O8 = Theorem 3.6′ (per-residue ordered stability; the keystone).**
For `a` governed by an irrational `L` and any branch datum, the real partial quotients
along the class eventually equal the branch formal floor values, at every depth.

Assembly: `Governs.toOn` + O5 (nondegeneracy) feed O6 (class bridge), whose conclusion
composes with O7 (tracking).  Note the class used is the *finest* one (level `J`),
which lies inside the level-`m` class for `m ≤ J` by `hcoh`/`hdvd`.
-/
theorem per_residue_stability (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (hgov : Governs L a) (J : ℕ) :
    ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
      realPQ m (a n) = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨M, c, K₀, hc, hnd⟩ := branch_nondeg β hL J
  obtain ⟨K₇, htrack⟩ := branch_tracking β hL J
  let Kbound := max K₀ K₇
  let Nsched : ℕ → ℕ := fun m => (∑ i ∈ Finset.Icc m J, 2 * M i) + Kbound + 1
  have hNsched0 : Nsched 0 - 1 = (Nsched 0 : ℤ) - 1 := by
    rfl
  have hbud : ∀ m ≤ J, 2 * M m < Nsched m := by
    exact fun m hm => lt_add_of_le_of_pos ( le_add_of_le_of_nonneg ( Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, hm ⟩ ) ) ( Nat.zero_le _ ) ) zero_lt_one;
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m := by
    intro m hm; simp +arith +decide [ Nsched ] ; ring;
    rw [ show Finset.Icc m J = Finset.Icc ( m + 1 ) J ∪ { m } by ext x; simp +decide ; omega, Finset.sum_union ] <;> norm_num ; ring ; norm_num
  generalize_proofs at *; (
  intro m hm
  have hnd' : ∀ᶠ n in atTop, n ≡ β.b J [MOD β.Ds J] → c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
    convert hnd ( Nsched 0 - 1 ) _ m hm using 1
    generalize_proofs at *; (
    lia);
    grind
  generalize_proofs at *; (
  have := @formal_stability_i_governs_on;
  specialize this { n | n ≡ β.b J [MOD β.Ds J] } a (Governs.toOn { n | n ≡ β.b J [MOD β.Ds J] } hgov) J M Nsched c hc hbud hsched (fun m hm => by
    convert hnd ( Nsched 0 - 1 ) ( Nat.le_sub_one_of_lt ( by
      exact lt_of_le_of_lt ( le_max_left _ _ ) ( Nat.lt_succ_of_le ( Nat.le_add_left _ _ ) ) ) ) m hm using 1
    generalize_proofs at *; (
    rw [ Nat.cast_sub ] <;> norm_num ; linarith [ show 0 < Nsched 0 from Nat.succ_pos _ ] ;)) m hm
  generalize_proofs at *; (
  filter_upwards [ this, htrack ( Nsched 0 - 1 ) ( by
    exact Nat.le_sub_one_of_lt ( lt_add_of_le_of_pos ( le_add_of_nonneg_of_le ( Nat.zero_le _ ) ( le_max_right _ _ ) ) zero_lt_one ) ) m hm ] with n hn hn' using by aesop;)))

/-! ## §D.  Per-branch degree growth (Lemma 5.2′) and divergence -/

/-
**O9 (divergence at pole depths, along the class).**  At a pole depth `m`, the
branch floor value tends to `+∞` along the class.  Proof route: `PoleDepth` means the
tower has a genuine pole part; positivity of the leading coefficient (for `m ≥ 1`, the
tower is an inverse of a positive-leading series, O4) makes the dominant term of
`bfloorVal` a positive-leading polynomial of positive degree on the class;
`pval_pos_of_leadingCoeff_pos` (proved, `OrderedFloor.lean`) supplies the lower bound.
-/
theorem bfloorVal_tendsto_atTop (hL : ¬ IsRat L) {m : ℕ} (hm : 1 ≤ m)
    (hpole : β.PoleDepth m) :
    Tendsto (fun k : ℕ => (bfloorVal (β.tower m) (β.Ds m) (β.b m)
        (β.b m % β.Ds m + k * β.Ds m) : ℝ)) atTop atTop := by
  -- From hpole (β.PoleDepth m), we know (β.tower m).order < 0. Since m ≥ 1, m = m' + 1 for m' ≥ 0.
  have h_order_neg : (β.tower m).order < 0 := by
    exact hpole;
  -- By `pval_tendsto_atTop`, we know that `Tendsto (fun n => pval (β.tower m) 0 n) atTop atTop`.
  have h_pval_tendsto : Filter.Tendsto (fun n => pval (β.tower m) 0 n) Filter.atTop Filter.atTop := by
    apply QPCF.pval_tendsto_atTop;
    · exact fun h => by simp +decide [ h ] at h_order_neg;
    · assumption;
    · exact le_of_lt h_order_neg;
    · -- By definition of `tower`, we know that `tower m = bgauss (tower (m - 1)) (Ds (m - 1)) (b (m - 1))`.
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by linarith);
      have h_leading_coeff_pos : 0 < (bfract (β.tower m') (β.Ds m') (β.b m')).leadingCoeff := by
        exact bfract_leadingCoeff_pos ( tower_not_isRat β hL m' ) _ _;
      have h_leading_coeff_pos : (bfract (β.tower m') (β.Ds m') (β.b m'))⁻¹ * (bfract (β.tower m') (β.Ds m') (β.b m')) = 1 := by
        exact inv_mul_cancel₀ ( by aesop );
      have h_leading_coeff_pos : (bfract (β.tower m') (β.Ds m') (β.b m'))⁻¹.leadingCoeff * (bfract (β.tower m') (β.Ds m') (β.b m')).leadingCoeff = 1 := by
        rw [ ← HahnSeries.leadingCoeff_mul, h_leading_coeff_pos, HahnSeries.leadingCoeff_one ];
      exact lt_of_not_ge fun h => by nlinarith!;
  -- By `pvalQ_cast`, we know that `((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ):ℝ) = pval (β.tower m) 0 n - (bconst (β.tower m) (β.Ds m) (β.b m) + (if bcorr (β.tower m) (β.Ds m) (β.b m) then 1 else 0))`.
  have h_cast : ∀ n : ℕ, ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ):ℝ) = pval (β.tower m) 0 n - (bconst (β.tower m) (β.Ds m) (β.b m) + (if bcorr (β.tower m) (β.Ds m) (β.b m) then 1 else 0)) := by
    intro n; rw [ bfloorVal ] ;
    split_ifs <;> norm_num [ pvalQ_cast ] ; ring;
  simp_all +decide [ Filter.tendsto_atTop_atTop ];
  exact fun x => by obtain ⟨ i, hi ⟩ := h_pval_tendsto ( x + ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) ; exact ⟨ i, fun n hin => by linarith [ hi ( β.b m % β.Ds m + n * β.Ds m ) ( by nlinarith [ Nat.zero_le ( β.b m % β.Ds m ), β.hDpos m ] ) ] ⟩ ;

/-
**O10 = Lemma 5.2′ (per-branch degree growth).**  Every branch tower of an
irrational series has infinitely many pole depths.

Proof route — this generalizes `Lemma51.lean` + `OrderedDegreeGrowth.lean`, and the
existing `ogaussG_order_infinitely_neg` is the trivial-branch special case: in an
all-`order ≥ 0` run, each tower step subtracts a rational constant in `[0,1)` (+0/1)
and inverts, i.e. runs a shifted rational continued-fraction step; rational-constant
exhaustion (`lemma_5_1`-style: the constants encountered form the CF of a rational and
terminate in `ℓ(c)` steps) forces a pole, since irrationality (`tower_not_isRat`)
rules out termination.  The `ocorr_forces_pole` phase analysis transfers with `ocorr`
replaced by the branch predicate `bcorr`.
-/
theorem btower_order_infinitely_neg (hL : ¬ IsRat L) :
    {m : ℕ | β.PoleDepth m}.Infinite := by
  by_contra h;
  obtain ⟨ N, hN ⟩ : ∃ N, ∀ m ≥ N, 0 ≤ (β.tower m).order := by
    exact Set.finite_iff_bddAbove.mp ( Classical.not_not.mp h ) |> fun ⟨ N, hN ⟩ => ⟨ N + 1, fun m hm => not_lt.mp fun contra => not_lt_of_ge ( hN contra ) hm ⟩;
  -- By induction on $k$, we show that $\beta.tower (N + k) = \text{ogaussG}^k (\beta.tower N)$.
  have h_ind : ∀ k, β.tower (N + k) = (ogaussG^[k] (β.tower N)) := by
    intro k;
    induction' k with k ih;
    · rfl;
    · rw [ Nat.add_succ, Function.iterate_succ_apply', ← ih ];
      exact bgauss_eq_ogaussG_of_order_nonneg ( hN _ ( Nat.le_add_right _ _ ) ) _ _;
  obtain ⟨ k, hk ⟩ := ogaussG_order_infinitely_neg ( β.tower_not_isRat hL N ) 0;
  grind

end BranchDatum

/-! ## §E.  The limit-point construction and unconditional Theorem 7.1 -/

/-- **O11 (adapted branch through an infinite set).**  Every infinite `S ⊆ ℕ` admits a
branch datum each of whose classes meets `S` in an infinite set.  Proof route:
dependent choice interleaving (i) `isFloorPeriod_exists` + `Nat.lcm` to refine the
schedule one depth at a time (using `IsFloorPeriod.of_dvd`), and (ii) infinite
pigeonhole on the finitely many residues mod `Ds (m+1)` inside the previous class.
This is the elementary form of "an infinite set clusters at a point of `Ẑ`". -/

/-
**Infinite pigeonhole on residues.**  An infinite set has an infinite residue class
for any positive modulus.
-/
theorem exists_infinite_class (T : Set ℕ) (hT : T.Infinite) (D : ℕ) (hD : 0 < D) :
    ∃ r : ℕ, {n ∈ T | n ≡ r [MOD D]}.Infinite := by
  by_contra! h_contra; simp_all +decide [ Nat.ModEq ] ;
  exact hT <| Set.Finite.subset ( Set.Finite.biUnion ( Set.finite_lt_nat D ) fun r hr => h_contra r ) fun x hx => by simp +decide ; have := Nat.mod_lt x hD; aesop;

/-
**The refinement step of O11.**  Given an infinite class `T = {n ∈ S | n ≡ b [MOD D]}`
and a series `F` (the next tower value), there is a refined modulus `D'` (a multiple of `D`
and a floor period of `F`) and residue `b'` (coherent with `b` mod `D`) whose class is still
infinite.
-/
theorem refine_step (F : ℚ⸨X⸩) (T : Set ℕ) (hT : T.Infinite) (D b : ℕ) (hD : 0 < D)
    (hTb : ∀ n ∈ T, n ≡ b [MOD D]) :
    ∃ D' b' : ℕ, 0 < D' ∧ D ∣ D' ∧ IsFloorPeriod F D' ∧ b' ≡ b [MOD D] ∧
      {n ∈ T | n ≡ b' [MOD D']}.Infinite ∧ (∀ n ∈ {n ∈ T | n ≡ b' [MOD D']}, n ≡ b' [MOD D']) := by
  obtain ⟨ P, hP ⟩ := isFloorPeriod_exists F;
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, {n ∈ T | n ≡ b' [MOD Nat.lcm D P]}.Infinite := by
    convert exists_infinite_class T hT ( Nat.lcm D P ) ( Nat.lcm_pos hD hP.1 ) using 1;
  refine' ⟨ Nat.lcm D P, b', _, _, _, _, hb', _ ⟩ <;> norm_num;
  · exact ⟨ hD, hP.1 ⟩;
  · exact Nat.dvd_lcm_left _ _;
  · exact IsFloorPeriod.of_dvd hP ( Nat.lcm_pos hD hP.1 ) ( Nat.dvd_lcm_right _ _ );
  · obtain ⟨ n, hn ⟩ := hb'.nonempty; have := hn.2.of_dvd ( Nat.dvd_lcm_left D P ) ; simp_all +decide [ Nat.ModEq ] ;

theorem exists_adapted_branch (L : ℚ⸨X⸩) (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m, {n ∈ S | n ≡ β.b m [MOD β.Ds m]}.Infinite := by
  by_contra! h_contra';
  -- Let's choose any $D$ and $b$ such that $D > 0$ and $b \equiv 0 \pmod{D}$.
  obtain ⟨D, b, hD_pos, hb_mod⟩ : ∃ D b : ℕ, 0 < D ∧ IsFloorPeriod L D ∧ {n ∈ S | n ≡ b [MOD D]}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ b [MOD D]}, n ≡ b [MOD D]) := by
    convert refine_step L S hS 1 0 ( by norm_num ) ( fun n _ => Nat.modEq_one .. ) using 1;
    simp +decide [ Nat.modEq_one ];
  have h_step : ∀ (D b : ℕ) (F : ℚ⸨X⸩), 0 < D → IsFloorPeriod F D → {n ∈ S | n ≡ b [MOD D]}.Infinite → ∃ (D' b' : ℕ), 0 < D' ∧ D ∣ D' ∧ IsFloorPeriod (bgauss F D b) D' ∧ b' ≡ b [MOD D] ∧ {n ∈ S | n ≡ b' [MOD D']}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ b' [MOD D']}, n ≡ b' [MOD D']) := by
    intros D b F hD_pos hF_period hS_inf
    obtain ⟨D', b', hD'_pos, hD'_div, hF'_period, hb'_mod, hS'_inf⟩ := refine_step (bgauss F D b) {n ∈ S | n ≡ b [MOD D]} (by
    exact hS_inf) D b hD_pos (by
    exact fun n hn => hn.2);
    use D', b';
    simp_all +decide [ Nat.ModEq ];
    exact hS'_inf.mono fun x hx => ⟨ hx.1.1, hx.2 ⟩;
  choose! D' b' hD' hb' using h_step;
  -- Define the sequences Ds and bfun recursively.
  have h_seq : ∃ (Ds : ℕ → ℕ) (bfun : ℕ → ℕ) (t : ℕ → ℚ⸨X⸩), Ds 0 = D ∧ bfun 0 = b ∧ t 0 = L ∧ ∀ m, Ds (m + 1) = D' (Ds m) (bfun m) (t m) ∧ bfun (m + 1) = b' (Ds m) (bfun m) (t m) ∧ t (m + 1) = bgauss (t m) (Ds m) (bfun m) := by
    use fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.1;
    use fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.2.1, fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.2.2;
    simp +decide [ Function.iterate_succ_apply' ];
  obtain ⟨ Ds, bfun, t, hDs, hbfun, ht, h ⟩ := h_seq;
  have h_seq : ∀ m, 0 < Ds m ∧ IsFloorPeriod (t m) (Ds m) ∧ {n ∈ S | n ≡ bfun m [MOD Ds m]}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ bfun m [MOD Ds m]}, n ≡ bfun m [MOD Ds m]) := by
    intro m; induction m <;> simp_all +decide ;
  have h_seq : ∀ m, t m = btower L Ds bfun m := by
    intro m; induction' m with m ih <;> simp_all +decide [ btower ] ;
  rename_i h_seq';
  obtain ⟨ m, hm ⟩ := h_contra' ⟨ Ds, bfun, fun m => h_seq' m |>.1, fun m => h m |>.1.symm ▸ hb' _ _ _ ( h_seq' m |>.1 ) ( h_seq' m |>.2.1 ) ( h_seq' m |>.2.2.1 ) |>.1, fun m => h m |>.2.1.symm ▸ hb' _ _ _ ( h_seq' m |>.1 ) ( h_seq' m |>.2.1 ) ( h_seq' m |>.2.2.1 ) |>.2.2.1, fun m => h_seq m ▸ h_seq' m |>.2.1 ⟩;
  exact hm.not_infinite <| h_seq' m |>.2.2.1

/-- General-sequence form of Theorem 7.1: same conclusion for any `a` governed by an
irrational `L` (Theorem 7.1 as the paper states it, with the governing-series hypothesis
made explicit).  Same assembly as O12 with `(L, a)` in place of
`(oneAddPow α, ratPowSeq α)`. -/
theorem collective_unboundedness_of_governs (L : ℚ⸨X⸩) (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  obtain ⟨β, hβ⟩ := exists_adapted_branch L S hS;
  refine Set.Infinite.mono ?_ ( β.btower_order_infinitely_neg hL |> Set.Infinite.diff <| Set.finite_singleton 0 );
  intro J hJ M;
  -- From `bfloorVal_tendsto_atTop β hL (show 1 ≤ J) (‹PoleDepth J›)`: the map `k ↦ (bfloorVal (β.tower J) D b (b % D + k*D):ℝ)` tends to `atTop`, so `∃ K₀, ∀ k ≥ K₀, M < (bfloorVal (β.tower J) D b (b % D + k*D):ℝ)`.
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, M < (bfloorVal (β.tower J) (β.Ds J) (β.b J) (β.b J % β.Ds J + k * β.Ds J) : ℝ) := by
    have := β.bfloorVal_tendsto_atTop hL ( Nat.pos_of_ne_zero hJ.2 ) hJ.1;
    exact Filter.eventually_atTop.mp ( this.eventually_gt_atTop M );
  -- From `per_residue_stability β hL a hgov J J (le_refl J)`: `∀ᶠ n in atTop, n ≡ b [MOD D] → realPQ J (a n) = (bfloorVal (β.tower J) D b n : ℝ)`; get `N₀` such that this holds for all `n ≥ N₀`.
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≡ β.b J [MOD β.Ds J] → realPQ J (a n) = (bfloorVal (β.tower J) (β.Ds J) (β.b J) n : ℝ) := by
    have := β.per_residue_stability hL a hgov J J (le_refl J);
    exact Filter.eventually_atTop.mp this;
  -- Since `{n ∈ S | n ≡ b [MOD D]}` is infinite, we can find `n ∈ S` such that `n ≡ b [MOD D]` and `n ≥ max N₀ ((K₀+1)*D)`.
  obtain ⟨n, hnS, hnMOD, hnN₀⟩ : ∃ n ∈ S, n ≡ β.b J [MOD β.Ds J] ∧ n ≥ max N₀ ((K₀ + 1) * β.Ds J) := by
    exact Exists.elim ( hβ J |> Set.Infinite.exists_gt <| Max.max N₀ ( ( K₀ + 1 ) * β.Ds J ) ) fun n hn => ⟨ n, hn.1.1, hn.1.2, hn.2.le ⟩;
  -- Since `n ≡ b [MOD D]` means `n % D = b % D`, we have `n = b % D + (n / D) * D` (from `Nat.div_add_mod`: `D*(n/D) + n%D = n`; rearrange with `n%D = b%D`). Also `n ≥ (K₀+1)*D` gives `n / D ≥ K₀`.
  have hn_eq : n = β.b J % β.Ds J + (n / β.Ds J) * β.Ds J := by
    rw [ ← hnMOD, Nat.mod_add_div' ]
  have hn_div : n / β.Ds J ≥ K₀ := by
    nlinarith [ Nat.div_add_mod n ( β.Ds J ), Nat.mod_lt n ( β.hDpos J ), le_max_right N₀ ( ( K₀ + 1 ) * β.Ds J ) ];
  grind +splitIndPred

/-- **O12 = Theorem 7.1, unconditional (the final target).**
For every non-integer rational `α` and every infinite `S ⊆ ℕ`, there are infinitely
many depths `J` at which `{PQ_J(((n+1)/n)^α) : n ∈ S}` is unbounded.  This is
`collective_unboundedness_of_governs` applied to `L = oneAddPow α`, `a = ratPowSeq α`
(irrationality and governance supplied by `ratPow_irrational_and_governed'`). -/
theorem collective_unboundedness_ratPow_unconditional (α : ℚ) (hα : α.den ≠ 1)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  collective_unboundedness_of_governs (oneAddPow α) (ratPow_irrational_and_governed' α hα).1
    (ratPowSeq α) (ratPow_irrational_and_governed' α hα).2 S hS

end QPCF