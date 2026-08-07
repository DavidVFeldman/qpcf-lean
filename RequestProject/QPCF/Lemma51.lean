import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalContinuedFraction

/-!
# Lemma 5.1 (Rational constant exhaustion)

This file formalizes **Lemma 5.1** of Section 5.1:

> Let `f ∈ Q((t))` be irrational, and suppose `Gᵐ(f) = c + g` where `c ∈ Q>0` and
> `0 ≠ g ∈ tQ[[t]]`.  Then after at most `ℓ(c)` further applications of `G` (where `ℓ(c)`
> is the continued-fraction length of `c ∈ Q`), the formal Gauss map produces a formal
> partial quotient of positive degree.

## The arithmetic formal Gauss map

The paper's formal Gauss map (Section 2.2) is the **arithmetic** one: the formal floor
`⌊F⌋` is the *quasi-polynomial* `n ↦ ⌊F(1/n)⌋` of Corollary 2.3 (it rounds the rational
constant term to an integer), and `G(F)(n) = 1/{F}(n)`.  This differs from the purely
*algebraic* Gauss map of `RequestProject.QPCF.FormalContinuedFraction` (which uses the
Laurent polynomial part `truncLT 1`), precisely in its treatment of the rational constant
term — and that difference is exactly what Lemma 5.1 is about.

We model the arithmetic Gauss map on `Q((t)) = LaurentSeries ℚ` in the regime where a
series `F` has nonnegative `t`-adic order (`F = c + O(t)`, i.e. it is in the "rational
constant" phase `c + g`):

* `afract F = F - C ⌊F.coeff 0⌋` — the arithmetic fractional part (subtract the integer
  part of the constant term `c = F.coeff 0`).  Its constant term is `Int.fract c`.
* `agauss F = (afract F)⁻¹` — the arithmetic Gauss map.

The **key observation** is that the constant terms of the iterates follow the ordinary
`ℚ`-Gauss map `ratGauss c = 1/⌊c⌋`-remainder `= (Int.fract c)⁻¹`, whose iteration is the
ordinary continued-fraction algorithm on the rational `c`.  This terminates
(`ratGauss_exhausts`), after which the fractional part is the pure tail `g`, whose inverse
has negative order — a **positive-degree** partial quotient.

## Main results

* `ratGauss_exhausts` — the crux (finiteness of the continued fraction of a rational):
  iterating `x ↦ (Int.fract x)⁻¹` from any `c ∈ ℚ` reaches an integer (`Int.fract = 0`).
* `lemma_5_1` — the arithmetic Gauss map, started from a rational-constant phase `c + g`
  with `c > 0` and nonzero tail `g`, produces a negative-order iterate after finitely many
  steps.
* `lemma_5_1_positive_degree` — restated: that iterate's formal floor has positive degree
  (`order ≤ -1`).
-/

namespace QPCF

open HahnSeries LaurentSeries GaussStructure
open scoped Classical

/-! ## The rational Gauss map and its termination -/

/-- The ordinary (real/rational) Gauss map `x ↦ 1/{x}`, i.e. inversion of the fractional
part.  On a rational `c` its iteration is the continued-fraction algorithm on `c`. -/
def ratGauss (x : ℚ) : ℚ := (Int.fract x)⁻¹

/-
**Denominator descent.**  If the fractional part of a rational `x` is nonzero, then
one step of the rational Gauss map strictly decreases the denominator.
-/
theorem ratGauss_den_lt {x : ℚ} (hx : Int.fract x ≠ 0) : (ratGauss x).den < x.den := by
  unfold ratGauss;
  rw [ Rat.inv_def ];
  rw [ Rat.divInt_eq_div, div_eq_mul_inv ];
  erw [ Rat.mul_den ] ; norm_num;
  split_ifs ; simp_all +decide;
  refine' lt_of_le_of_lt ( Nat.div_le_self _ _ ) _;
  rw [ ← Int.ofNat_lt, Int.natAbs_of_nonneg ( Rat.num_nonneg.mpr ( Int.fract_nonneg x ) ) ] ; simpa [ Rat.lt_iff ] using Int.fract_lt_one x

/-
**The crux of Lemma 5.1 (rational-constant exhaustion).**  Iterating the rational
Gauss map `x ↦ (Int.fract x)⁻¹` from any rational `c` reaches an integer (i.e. a point
with vanishing fractional part) after finitely many steps.  This is the finiteness of the
continued fraction of a rational number.
-/
theorem ratGauss_exhausts (c : ℚ) : ∃ L : ℕ, Int.fract (ratGauss^[L] c) = 0 := by
  by_contra! h_contra;
  -- By definition of `ratGauss`, the sequence of denominators is strictly decreasing.
  have h_denom_decreasing : StrictAnti (fun L => (ratGauss^[L] c).den) := by
    refine' strictAnti_nat_of_succ_lt _;
    intro n; rw [ Function.iterate_succ_apply' ] ; exact ratGauss_den_lt ( h_contra n ) ;
  exact absurd ( Set.infinite_range_of_injective h_denom_decreasing.injective ) ( Set.not_infinite.mpr <| Set.finite_iff_bddAbove.mpr ⟨ _, Set.forall_mem_range.mpr fun L => h_denom_decreasing.antitone L.zero_le ⟩ )

/-! ## The arithmetic formal Gauss map on `Q((t))` -/

/-- The **arithmetic** fractional part on `Q((t))`: subtract the integer part
`⌊F.coeff 0⌋` of the constant term.  (In the rational-constant phase `F = c + g`, this is
`{c} + g`, matching the paper's `{F}(n) = F(n) − ⌊F(n)⌋` for large `n`.) -/
noncomputable def afract (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - HahnSeries.C (⌊F.coeff 0⌋ : ℚ)

/-- The **arithmetic** formal Gauss map on `Q((t))`, `G(F) = 1/{F}`. -/
noncomputable def agauss (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (afract F)⁻¹

@[simp] theorem afract_coeff_zero (F : ℚ⸨X⸩) : (afract F).coeff 0 = Int.fract (F.coeff 0) := by
  unfold afract
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, Int.fract]

theorem afract_coeff_ne (F : ℚ⸨X⸩) {i : ℤ} (hi : i ≠ 0) : (afract F).coeff i = F.coeff i := by
  unfold afract
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi, sub_zero]

/-
The tail `F - C(F.coeff 0)` of `afract F` equals that of `F`.
-/
theorem afract_sub_const (F : ℚ⸨X⸩) :
    afract F - HahnSeries.C ((afract F).coeff 0) = F - HahnSeries.C (F.coeff 0) := by
  rw [afract_coeff_zero, afract, sub_sub, ← map_add]
  congr 2
  rw [Int.floor_add_fract]

/-! ## Order/leading-coefficient facts about inversion -/

/-
Inversion of an order-`0` (nonzero-constant-term) Laurent series: the inverse again
has order `0`, and its constant term is the inverse of the original constant term.
-/
theorem inv_order_zero {h : ℚ⸨X⸩} (h0 : h.order = 0) (hne : h ≠ 0) :
    (h⁻¹).order = 0 ∧ (h⁻¹).coeff 0 = (h.coeff 0)⁻¹ := by
  have h_inv_order : order h⁻¹ = 0 := by
    grind +suggestions;
  have h_inv_coeff : (h * h⁻¹).coeff 0 = h.coeff 0 * (h⁻¹).coeff 0 := by
    convert HahnSeries.coeff_mul_order_add_order h h⁻¹ using 1;
    · rw [ h0, h_inv_order, add_zero ];
    · rw [ HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h0, h_inv_order ];
  rw [ mul_inv_cancel₀ hne ] at h_inv_coeff;
  exact ⟨ h_inv_order, eq_inv_of_mul_eq_one_right <| h_inv_coeff.symm.trans <| by erw [ HahnSeries.coeff_one ] ; aesop ⟩

/-
Inversion of a nonzero series of order `≥ 1` yields a series of negative order.
-/
theorem inv_order_neg {h : ℚ⸨X⸩} (h1 : 1 ≤ h.order) (hne : h ≠ 0) : (h⁻¹).order < 0 := by
  rw [ QPCF.order_inv_eq hne ];
  cases h1 : order h <;> aesop

/-
If the inverse of a nonzero series is a constant, the series itself is a constant.
-/
theorem inv_const_of_const {h : ℚ⸨X⸩} (_hne : h ≠ 0)
    (hc : h⁻¹ - HahnSeries.C ((h⁻¹).coeff 0) = 0) : h - HahnSeries.C (h.coeff 0) = 0 := by
  -- From `hc`, `h⁻¹ = HahnSeries.C ((h⁻¹).coeff 0)` (rearrange `h⁻¹ - C a = 0`).
  have h_inv_const : h⁻¹ = C ((h⁻¹).coeff 0) := by
    exact eq_of_sub_eq_zero hc;
  rw [ eq_comm ] at h_inv_const;
  replace h_inv_const := congr_arg ( fun x => x⁻¹ ) h_inv_const ; simp_all +decide [ inv_inv ] ;
  rw [ ← h_inv_const, sub_eq_zero ];
  erw [ HahnSeries.inv_single ] ; aesop

/-! ## One step and one terminal step of the arithmetic Gauss map -/

/-
**One rational-phase step.**  If `F` is in the rational-constant phase (`order ≥ 0`)
with nonzero tail and *non-integer* constant term `c = F.coeff 0`, then `agauss F` is again
in the rational-constant phase with nonzero tail, and its constant term is `ratGauss c`.
-/
theorem agauss_step {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) (hnint : Int.fract (F.coeff 0) ≠ 0) :
    0 ≤ (agauss F).order ∧ agauss F - HahnSeries.C ((agauss F).coeff 0) ≠ 0 ∧
      (agauss F).coeff 0 = ratGauss (F.coeff 0) := by
  refine' ⟨ _, _, _ ⟩;
  · -- Since `afract F` is nonzero, we can apply `inv_order_zero` to get `(agauss F).order = 0`.
    have h_order_zero : (agauss F).order = 0 := by
      apply (inv_order_zero _ _).left;
      · refine' le_antisymm _ _;
        · refine' HahnSeries.order_le_of_coeff_ne_zero _;
          aesop;
        · -- Since $F$ has order at least $0$, and the floor of $F$ is a constant polynomial, the order of $F - \text{floor}(F)$ is at least $0$.
          have h_order_afract : ∀ i : ℤ, i < 0 → (afract F).coeff i = 0 := by
            intro i hi
            rw [afract_coeff_ne F (ne_of_lt hi)]
            exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
          grind +suggestions;
      · exact fun h => hnint <| by simpa [ afract_coeff_zero ] using congr_arg ( fun f => f.coeff 0 ) h;
    linarith;
  · intro h;
    convert inv_const_of_const ( show afract F ≠ 0 from ?_ ) h using 1;
    · grind +suggestions;
    · exact ne_of_apply_ne ( fun f => f.coeff 0 ) ( by simpa [ afract_coeff_zero ] using hnint );
  · rw [ show agauss F = ( afract F ) ⁻¹ from rfl ];
    rw [ inv_order_zero _ _ |>.2 ];
    · rw [ afract_coeff_zero, ratGauss ];
    · refine' le_antisymm _ _;
      · refine' HahnSeries.order_le_of_coeff_ne_zero _;
        aesop;
      · -- Since $F$ has order at least $0$, and the floor of $F$ is a constant polynomial, the order of $F - \text{floor}(F)$ is at least $0$.
        have h_order_afract : ∀ i : ℤ, i < 0 → (afract F).coeff i = 0 := by
          intro i hi
          rw [afract_coeff_ne F (ne_of_lt hi)]
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
        grind +suggestions;
    · exact fun h => hnint <| by simpa [ afract_coeff_zero ] using congr_arg ( fun f => f.coeff 0 ) h;

/-
**The terminal step.**  When the constant term of `F` is an integer (`Int.fract = 0`),
the arithmetic fractional part is the pure tail `g`; since `g ≠ 0` has order `≥ 1`, the
Gauss image `agauss F` has negative order — a partial quotient of positive degree.
-/
theorem agauss_terminal {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) (hint : Int.fract (F.coeff 0) = 0) :
    (agauss F).order < 0 := by
  -- By `fract_coeff_ne` (with `i ≠ 0`) and `HahnSeries.coeff_eq_zero_of_lt_order` (with `i < 0 ≤ F.order`), we get `(afract F).coeff i = F.coeff i = 0` for `i < 0`.
  have h_afract_lt_zero : ∀ i < 0, (afract F).coeff i = 0 := by
    intro i hi
    rw [afract_coeff_ne F (ne_of_lt hi)]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
  have h_afract_ge_one : 1 ≤ (afract F).order := by
    refine' le_of_not_gt fun h => _;
    have h_afract_zero : (afract F).coeff ((afract F).order) = 0 := by
      cases lt_or_eq_of_le ( show order ( afract F ) ≤ 0 from Int.le_of_lt_add_one h ) <;> aesop;
    have hne : afract F ≠ 0 := by
      rw [afract]
      have hc : (⌊F.coeff 0⌋ : ℚ) = F.coeff 0 := by
        have h0 := hint; rw [Int.fract] at h0; linarith
      rw [hc]; exact htail
    exact HahnSeries.coeff_order_ne_zero hne h_afract_zero
  apply inv_order_neg h_afract_ge_one
  intro h
  rw [h, HahnSeries.order_zero] at h_afract_ge_one
  exact absurd h_afract_ge_one (by norm_num)

/-
**Invariant along the run.**  As long as the rational Gauss iterates
`ratGauss^[j] c` have not reached an integer for `j < L`, the arithmetic Gauss iterates
`agauss^[L] F` stay in the rational-constant phase, keep a nonzero tail, and track the
rational Gauss iterates on the constant term.
-/
theorem agauss_iterate_invariant {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∀ L : ℕ, (∀ j < L, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) →
      0 ≤ (agauss^[L] F).order ∧
      agauss^[L] F - HahnSeries.C ((agauss^[L] F).coeff 0) ≠ 0 ∧
      (agauss^[L] F).coeff 0 = ratGauss^[L] (F.coeff 0) := by
  intro L hL;
  induction' L with L ih;
  · aesop;
  · rw [ Function.iterate_succ_apply' ];
    convert agauss_step _ _ _ using 1;
    · simp +decide [ Function.iterate_succ_apply', ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) ];
    · exact ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.1;
    · exact ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.2.1;
    · rw [ ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.2.2 ] ; exact hL L ( Nat.lt_succ_self L )

/-! ## Lemma 5.1 -/

/-
**Lemma 5.1 (Rational constant exhaustion).**  Suppose `F ∈ Q((t))` is in the
rational-constant phase `F = c + g`: it has nonnegative `t`-adic order, positive rational
constant term `c = F.coeff 0 > 0`, and a nonzero tail `g = F − C c ≠ 0` (so
`0 ≠ g ∈ tQ[[t]]`).  Then after finitely many applications of the arithmetic Gauss map the
iterate has negative order — i.e. the formal Gauss map produces a formal partial quotient
of positive degree.

(The hypothesis `c > 0` is the paper's `c ∈ Q>0`; the number of steps is at most
`ℓ(c) + 1`, `ℓ(c)` being the continued-fraction length of `c`.)
-/
theorem lemma_5_1 {F : ℚ⸨X⸩} (hord : 0 ≤ F.order) (_hpos : 0 < F.coeff 0)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, (agauss^[L] F).order < 0 := by
  have := @agauss_iterate_invariant;
  -- Apply `ratGauss_exhausts` to `F.coeff 0`.
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, Int.fract (ratGauss^[L₀] (F.coeff 0)) = 0 :=
    ratGauss_exhausts (F.coeff 0)
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, (∀ j < L₁, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) ∧ Int.fract (ratGauss^[L₁] (F.coeff 0)) = 0 := by
    exact ⟨ Nat.find ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ), fun j hj => Nat.find_min ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ) hj, Nat.find_spec ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ) ⟩;
  specialize this hord htail L₁ hL₁.1;
  exact ⟨ L₁ + 1, by simpa only [ Function.iterate_succ_apply' ] using agauss_terminal ( by aesop ) ( by aesop ) ( by aesop ) ⟩

/-
**Lemma 5.1, positive-degree form.**  The negative-order iterate of `lemma_5_1` has a
formal floor (polynomial part) of positive degree: its `t`-adic order is `≤ -1`, so it is a
nonconstant polynomial in `t⁻¹`.
-/
theorem lemma_5_1_positive_degree {F : ℚ⸨X⸩} (hord : 0 ≤ F.order) (hpos : 0 < F.coeff 0)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, ((fieldLaurentGauss ℚ).floor (agauss^[L] F)).order ≤ -1 := by
  obtain ⟨ L, hL ⟩ := lemma_5_1 hord hpos htail;
  use L;
  rw [ order_floor_eq_of_order_nonpos ];
  · exact Int.le_of_lt_add_one hL;
  · aesop;
  · exact le_of_lt hL

end QPCF