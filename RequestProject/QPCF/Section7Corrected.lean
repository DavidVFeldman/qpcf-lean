import Mathlib
import RequestProject.QPCF.Section7
import RequestProject.QPCF.Section7Concrete
import RequestProject.QPCF.OrderedFloor
import RequestProject.QPCF.OrderedDegreeGrowth
import RequestProject.QPCF.BinomialSeries

/-!
# Theorem 7.1 (Collective unboundedness) for `(1+t)^α`: the corrected route

`RequestProject.QPCF.Section7Concrete` states Theorem 7.1 for `aₙ = ((n+1)/n)^α` as
`collective_unboundedness_ratPow`, reducing it to a single hypothesis `hstab` asserting that
the real partial quotients `realPQ J (aₙ)` eventually equal the value
`pval (afloorG (agaussG^[J] (1+t)^α)) K n` of one Laurent series built with the **naive**
arithmetic floor `afloorG`.

**That `hstab` is not satisfiable for `(1+t)^α`.**  Two independent obstructions:

1. *(Wrong floor — off by one.)*  The paper's formal floor (Definition 2.4 / Corollary 2.3)
   is the floor in the `t`-infinitesimal ordering of `ℚ((t))`, which — when the constant term
   is an integer — subtracts `1` if the leading coefficient of the positive-exponent tail is
   negative.  The naive `afloorG` omits this correction.  The two floors differ by exactly
   the constant `1` on such series (`ofloorG_eq_afloorG_or`); a concrete witness is recorded
   here as `afloorG_overpredicts`.  For `(1+t)^{1/3}` the correction is already needed at
   depth `1`, where the true `PQ_1 = 3n` but the naive prediction is `3n+1`.

2. *(Quasi-polynomials vs. a single Laurent series.)*  The paper's formal partial quotients
   `af_m(n)` are genuine *quasi-polynomials* (period `> 1`), stated per residue class
   `n ≡ r (mod M)` (Theorem 3.6(i)).  For `(1+t)^α` they really do have period `> 1`
   (e.g. `α = 1/3` gives `PQ_5 ≈ 3n/14`, period `14`).  A single Laurent series' `pval` is a
   period-`1` polynomial and cannot represent these.

So `collective_unboundedness_ratPow` is a *true implication* whose hypothesis is
unsatisfiable, hence useless.  This file gives the **sound** replacement:

* `collective_unboundedness_of_tendsto` — the correct general transfer: if there are
  infinitely many depths `J` at which `|realPQ J (aₙ)|` diverges (`Tendsto … atTop atTop`),
  then for every infinite `S ⊆ ℕ` the target unboundedness set is infinite.  This is exactly
  the topological core the paper uses, with a satisfiable hypothesis.
* `collective_unboundedness_ratPow_corrected` — Theorem 7.1 for `(1+t)^α`, reduced to the
  honest residual content `htend`: infinitely many diverging depths.  Unlike the old `hstab`,
  `htend` is *true* (the ordered formal continued fraction of `(1+t)^α` has infinitely many
  pole depths, at which `realPQ_J(aₙ) → ∞`).

The correct algebraic input the paper calls "positive leading coefficients" is discharged
here *for the ordered floor*: `ofractG_leadingCoeff_pos` (in `OrderedFloor`) shows the ordered
fractional part always has a positive leading coefficient, and `pval_ofractG_mem_Ioo` turns
this into the analytic non-degeneracy `0 < pval {Gᵐ L} < 1` used by Theorem 3.6(i).

What remains to make `htend` unconditional for `(1+t)^α` is the ordered-floor analog of
Theorem 3.6(i) (per residue class) together with the ordered-floor degree growth
(Lemma 5.2) — a larger construction recorded in `REMAINING_TO_VERIFY.md`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-! ## The corrected general transfer (satisfiable hypothesis) -/

/-- **Collective unboundedness, correct general form.**  If there are infinitely many depths
`J` at which `|realPQ J (a n)|` tends to `∞`, then for every infinite `S ⊆ ℕ` there are
infinitely many depths `J` with `{realPQ J (a n) : n ∈ S}` unbounded.

This is the topological core of Theorem 7.1 with a hypothesis that is actually satisfiable
(unlike the naive single-series `hstab`): `Tendsto (…) atTop atTop` at depth `J` means the
`J`-th real partial quotient grows without bound in `n`, which is what happens at the pole
depths of the (correct, ordered) formal continued fraction. -/
theorem collective_unboundedness_of_tendsto (a : ℕ → ℝ)
    (hinf : {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop}.Infinite)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  apply Set.Infinite.mono (s := {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop})
  · intro J hJ M
    have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ J (a n)| := hJ.eventually (eventually_gt_atTop M)
    obtain ⟨n, hnS, hMn⟩ :=
      ((frequently_atTop_of_infinite hS).and_eventually hev).exists
    exact ⟨n, hnS, hMn⟩
  · exact hinf

/-! ## Documentation: the naive arithmetic floor over-predicts -/

/-
A concrete witness that the naive arithmetic floor `afloorG` is **not** the paper's
formal floor.  For `F = 1 - t` (constant term the integer `1`, positive-exponent tail `-t`
with negative leading coefficient), the naive floor rounds the constant to `⌊1⌋ = 1`
(`afloorG F = C 1`), whereas the correct ordered floor applies the Corollary 2.3 correction
(`ofloorG F = 0`).  Evaluated, `F(n) = 1 - 1/n ∈ (0,1)` for `n ≥ 2`, so the true floor is
`0` — matching `ofloorG`, not `afloorG`.
-/
theorem afloorG_overpredicts :
    afloorG ((1 : ℚ⸨X⸩) - HahnSeries.single (1 : ℤ) (1 : ℚ)) = HahnSeries.C (1 : ℚ) ∧
    ofloorG ((1 : ℚ⸨X⸩) - HahnSeries.single (1 : ℤ) (1 : ℚ)) = 0 ∧
    ∀ n : ℕ, 2 ≤ n → ⌊(1 : ℝ) - 1 / (n : ℝ)⌋ = 0 := by
  refine' ⟨ _, _, _ ⟩;
  · unfold afloorG;
    ext ; norm_num [ HahnSeries.coeff_one, HahnSeries.coeff_single ];
    grind;
  · unfold ofloorG;
    unfold ocorr; simp +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single ] ;
    rw [ if_pos ];
    · ext ; simp +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single ];
      grind;
    · rw [ show ( 1 - ( single 1 ) 1 - ( truncLT 1 ) ( 1 - ( single 1 ) 1 ) : ℚ⸨X⸩ ) = - ( single 1 ) 1 from ?_ ];
      · simp +decide [ HahnSeries.leadingCoeff ];
        simp +decide [ WithTop.recTopCoe ];
      · ext i ; by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;> simp +decide [ hi, hi' ];
  · exact fun n hn => Int.floor_eq_zero_iff.mpr ⟨ sub_nonneg.mpr <| div_le_self zero_le_one <| mod_cast by linarith, sub_lt_self _ <| by positivity ⟩

/-! ## The "positive leading coefficient" analytic input, discharged for the ordered floor -/

/-
**Non-degeneracy (analytic form), automatic for the ordered floor.**  For any `F` whose
ordered fractional part `{F} = ofractG F` is nonzero, and any truncation order `K` at least
its `t`-adic order, the Poincaré value `pval {F} K n` eventually lies strictly between `0`
and `1`.  This is the analytic non-degeneracy required by Theorem 3.6(i) — the paper's
"positive leading coefficient / distance from `ℤ`" hypothesis — and it holds *automatically*
because the ordered fractional part has positive leading coefficient
(`ofractG_leadingCoeff_pos`) and constant term `≤ 1`.
-/
theorem pval_ofractG_mem_Ioo (F : ℚ⸨X⸩) (h : ofractG F ≠ 0) (K : ℤ)
    (hK1 : (ofractG F).order ≤ K) (hK2 : ((1 : ℚ⸨X⸩) - ofractG F).order ≤ K) :
    ∀ᶠ n : ℕ in atTop, 0 < pval (ofractG F) K n ∧ pval (ofractG F) K n < 1 := by
  have h_pos : ∀ᶠ n : ℕ in atTop, 0 < pval (ofractG F) K n := by
    apply pval_pos_of_leadingCoeff_pos (ofractG F) h (ofractG_order_nonneg F) K hK1 (ofractG_leadingCoeff_pos F h);
  have h_neg : ∀ᶠ n : ℕ in atTop, 0 < pval (1 - ofractG F) K n := by
    apply pval_pos_of_leadingCoeff_pos (1 - ofractG F) (oneSub_ofractG_ne_zero F) (oneSub_ofractG_order_nonneg F) K hK2 (oneSub_ofractG_leadingCoeff_pos F);
  filter_upwards [ h_pos, h_neg, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'';
  simp_all +decide [ sub_eq_add_neg, pval_add, pval_neg, pval_one ];
  exact hn'.trans_le ( by rw [ pval_one K ( by linarith [ show 0 ≤ K from le_trans ( ofractG_order_nonneg F ) hK1 ] ) n ( by linarith ) ] )

/-! ## Theorem 7.1 for `(1+t)^α`, corrected -/

/-- **Theorem 7.1 (collective unboundedness), `aₙ = ((n+1)/n)^α`, corrected form.**

For `α ∈ ℚ ∖ ℤ` (`hα : α.den ≠ 1`) the governing series `(1+t)^α` is irrational
(`oneAddPow_not_isRat hα`) and governs `aₙ` (`oneAddPow_governs`).  Given the honest residual
input `htend` — infinitely many depths `J` at which `|realPQ J (aₙ)|` diverges — for every
infinite `S ⊆ ℕ` there are infinitely many depths at which `{PQ_J(aₙ) : n ∈ S}` is unbounded.

This replaces `collective_unboundedness_ratPow`, whose hypothesis `hstab` (a single Laurent
series with the naive floor) is unsatisfiable; see the module docstring and
`afloorG_overpredicts`.  `htend` is the *true* residual content: it holds because the ordered
formal continued fraction of `(1+t)^α` has infinitely many pole depths (verified
numerically), at which the real partial quotients grow without bound. -/
theorem collective_unboundedness_ratPow_corrected (α : ℚ)
    (htend : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  collective_unboundedness_of_tendsto (ratPowSeq α) htend S hS

/-- The set of *ordered* pole depths of an irrational `L` is infinite — the ordered-floor
degree growth (`ogaussG_order_infinitely_neg`, the correct Lemma 5.2). -/
theorem ordered_pole_depths_infinite {L : ℚ⸨X⸩} (hL : ¬ IsRat L) :
    {J : ℕ | (ogaussG^[J] L).order < 0}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨j, hj, hjneg⟩ := ogaussG_order_infinitely_neg hL (B + 1)
  have := hB (show j ∈ {J : ℕ | (ogaussG^[J] L).order < 0} from hjneg)
  omega

/-- **Theorem 7.1 for `(1+t)^α`, reduced to per-pole-depth real stability.**

Using the ordered-floor degree growth (`ordered_pole_depths_infinite`: infinitely many depths
`J` with `(ogaussG^[J] (1+t)^α).order < 0`), the only remaining input is `hstab`: at each such
*pole depth* the real partial quotient `|PQ_J(aₙ)|` diverges.  This isolates the honest
residual precisely — the ordered-floor analog of Theorem 3.6(i) (per residue class) at pole
depths — with the "infinitely many depths" and "positive leading coefficient / non-degeneracy"
inputs already discharged (`ordered_pole_depths_infinite`, `pval_ofractG_mem_Ioo`). -/
theorem collective_unboundedness_ratPow_of_pole_stability (α : ℚ) (hα : α.den ≠ 1)
    (hstab : ∀ J : ℕ, (ogaussG^[J] (oneAddPow α)).order < 0 →
        Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite := by
  have hinf : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite := by
    apply Set.Infinite.mono (s := {J : ℕ | (ogaussG^[J] (oneAddPow α)).order < 0})
    · intro J hJ; exact hstab J hJ
    · exact ordered_pole_depths_infinite (oneAddPow_not_isRat hα)
  exact collective_unboundedness_of_tendsto (ratPowSeq α) hinf S hS

/-- Companion record (unchanged from `Section7Concrete`): the governing hypotheses of the
concrete family are discharged — `(1+t)^α` is irrational and governs `((n+1)/n)^α`. -/
theorem ratPow_irrational_and_governed' (α : ℚ) (hα : α.den ≠ 1) :
    ¬ IsRat (oneAddPow α) ∧ Governs (oneAddPow α) (ratPowSeq α) :=
  ⟨oneAddPow_not_isRat hα, oneAddPow_governs α⟩

end QPCF