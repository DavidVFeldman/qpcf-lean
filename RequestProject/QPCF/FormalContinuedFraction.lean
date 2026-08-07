import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalGaussMap
import RequestProject.QPCF.LaurentRational

/-!
# The formal continued fraction (Construction 2.5) and termination ⇒ rationality

This file builds the **iterated** formal Gauss map on `Q((t)) = LaurentSeries ℚ`,
turning the single-step results of `RequestProject.QPCF.FormalGaussMap` into the formal
continued fraction of **Construction 2.5**, and proves one direction of the
characterization of termination:

* `gaussIter m f = G^m f` — the iterated formal Gauss map.
* `formalPartialQuotient m f = ⌊G^m f⌋` — the `m`-th formal partial quotient `af_m`.
* `Terminates f` — the formal continued fraction *terminates* when some iterate has
  vanishing fractional part (`{G^m f} = 0`), i.e. `G^m f` is already a polynomial in
  `t⁻¹`.  This is exactly the terminating condition of Construction 2.5.
* **`terminates_isRat`** — *if the formal continued fraction terminates then `f` is a
  rational function* (`f ∈ Q(t)`, in the sense of `QPCF.IsRat`).  This is the "easy"
  direction of Construction 2.5's statement that *"the formal continued fraction
  terminates iff `F ∈ Q(t)`"*.  (The converse — Proposition 3.5 — rests on the
  degree-growth Lemma 5.2 and is not formalized here.)

The proof of `terminates_isRat` is a clean induction using two facts that are of
independent interest:

* `isRat_floor` : the formal floor `⌊g⌋` of any Laurent series is a rational function
  (it is a Laurent *polynomial*: `⌊g⌋ = truncLT 1 g` has finite support, being bounded
  above by `0` and below by the `t`-adic order of `g`); and
* `isRat_of_isRat_gauss` : if `G(g)` is rational then so is `g` (since
  `g = ⌊g⌋ + {g}` and `{g} = G(g)⁻¹`).
-/

namespace QPCF

open HahnSeries GaussStructure LaurentSeries
open scoped RatFunc

/-- The iterated formal Gauss map `G^m` on `Q((t))` (Construction 2.5). -/
noncomputable def gaussIter (m : ℕ) (f : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).gauss^[m] f

@[simp] theorem gaussIter_zero (f : ℚ⸨X⸩) : gaussIter 0 f = f := rfl

theorem gaussIter_succ (m : ℕ) (f : ℚ⸨X⸩) :
    gaussIter (m + 1) f = gaussIter m ((fieldLaurentGauss ℚ).gauss f) := by
  simp only [gaussIter, Function.iterate_succ, Function.comp_apply]

theorem gaussIter_succ' (m : ℕ) (f : ℚ⸨X⸩) :
    gaussIter (m + 1) f = (fieldLaurentGauss ℚ).gauss (gaussIter m f) := by
  simp only [gaussIter, Function.iterate_succ', Function.comp_apply]

/-- The `m`-th formal partial quotient `af_m(n) = ⌊G^m F⌋` (Construction 2.5). -/
noncomputable def formalPartialQuotient (m : ℕ) (f : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).floor (gaussIter m f)

/-- The formal continued fraction of `f` **terminates** if some iterate has vanishing
fractional part (equivalently `G^m f` is already a polynomial in `t⁻¹`).  This is the
terminating condition of Construction 2.5. -/
def Terminates (f : ℚ⸨X⸩) : Prop :=
  ∃ m, (fieldLaurentGauss ℚ).fract (gaussIter m f) = 0

/-- Every monomial `c · t^k` is a rational function. -/
theorem isRat_single (k : ℤ) (c : ℚ) : IsRat (single k c) := by
  refine ⟨RatFunc.X ^ k * (Polynomial.C c : RatFunc ℚ), ?_⟩
  have hcoe : ∀ r : RatFunc ℚ, (r : ℚ⸨X⸩) = algebraMap (RatFunc ℚ) ℚ⸨X⸩ r := fun _ => rfl
  rw [hcoe, map_mul, map_zpow₀]
  rw [show algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = single 1 1 from RatFunc.coe_X]
  rw [show algebraMap (RatFunc ℚ) ℚ⸨X⸩ (Polynomial.C c : RatFunc ℚ) = single 0 c from by
        rw [← hcoe, ← RatFunc.coe_coe, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply]]
  rw [← RatFunc.single_zpow, single_mul_single]; simp

/-- A Laurent series whose support is contained in a finite set of exponents is a
finite `ℚ`-linear combination of monomials, hence a rational function. -/
theorem isRat_of_support_subset (s : Finset ℤ) :
    ∀ x : ℚ⸨X⸩, x.support ⊆ ↑s → IsRat x := by
  induction s using Finset.induction with
  | empty =>
    intro x hx
    simp only [Finset.coe_empty, Set.subset_empty_iff] at hx
    have hx0 : x = 0 := by
      ext i
      have : i ∉ x.support := by rw [hx]; exact Set.notMem_empty i
      simpa [HahnSeries.mem_support] using this
    rw [hx0]; exact isRat_zero
  | insert a s _ ih =>
    intro x hx
    set x' := x - single a (x.coeff a) with hx'
    have hsub : x'.support ⊆ ↑s := by
      intro y hy
      rw [HahnSeries.mem_support] at hy
      by_cases hya : y = a
      · exfalso; apply hy; simp [hx', hya]
      · have hyx : y ∈ x.support := by
          rw [HahnSeries.mem_support]
          simp only [hx', HahnSeries.coeff_sub, HahnSeries.coeff_single] at hy
          simpa [hya] using hy
        have hmem := hx hyx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
        rcases hmem with h | h
        · exact absurd h hya
        · exact h
    have hxeq : x = x' + single a (x.coeff a) := by rw [hx']; ring
    rw [hxeq]
    exact (ih x' hsub).add (isRat_single a (x.coeff a))

/-- Any Laurent series with finite support is a rational function. -/
theorem isRat_of_support_finite {x : ℚ⸨X⸩} (h : x.support.Finite) : IsRat x := by
  apply isRat_of_support_subset h.toFinset
  intro y hy; simp only [Set.Finite.coe_toFinset]; exact hy

/-- The formal floor `⌊g⌋ = truncLT 1 g` has finite support: it is contained in the
integer interval `[order g, 0]`. -/
theorem support_floor_finite (g : ℚ⸨X⸩) :
    ((fieldLaurentGauss ℚ).floor g).support.Finite := by
  show (HahnSeries.truncLT (1 : ℤ) g).support.Finite
  rw [HahnSeries.support_truncLT]
  have hbb : BddBelow g.support := ⟨g.order, fun y hy => order_le_of_coeff_ne_zero hy⟩
  obtain ⟨L, hL⟩ := hbb
  apply Set.Finite.subset (Set.finite_Icc L 0)
  intro y hy
  simp only [Set.mem_setOf_eq] at hy
  simp only [Set.mem_Icc]
  exact ⟨hL hy.1, by omega⟩

/-- **The formal floor is a rational function.**  `⌊g⌋` is a Laurent polynomial, hence
lies in `Q(t)`. -/
theorem isRat_floor (g : ℚ⸨X⸩) : IsRat ((fieldLaurentGauss ℚ).floor g) :=
  isRat_of_support_finite (support_floor_finite g)

/-- **If `G(g)` is rational, so is `g`.**  Indeed `g = ⌊g⌋ + {g}` and `{g} = G(g)⁻¹`. -/
theorem isRat_of_isRat_gauss {g : ℚ⸨X⸩}
    (h : IsRat ((fieldLaurentGauss ℚ).gauss g)) : IsRat g := by
  have hsplit : g = (fieldLaurentGauss ℚ).floor g + (fieldLaurentGauss ℚ).fract g := by
    simp [GaussStructure.fract]
  have hfr : (fieldLaurentGauss ℚ).fract g = ((fieldLaurentGauss ℚ).gauss g)⁻¹ := by
    rw [gauss_eq_inv, inv_inv]
  rw [hsplit, hfr]
  exact (isRat_floor g).add h.inv

/-- Auxiliary induction: if the `m`-th iterate of the formal Gauss map has vanishing
fractional part, then `f` is rational. -/
theorem fract_gaussIter_zero_isRat :
    ∀ (m : ℕ) (f : ℚ⸨X⸩), (fieldLaurentGauss ℚ).fract (gaussIter m f) = 0 → IsRat f := by
  intro m
  induction m with
  | zero =>
    intro f hm
    rw [gaussIter_zero] at hm
    have hf : f = (fieldLaurentGauss ℚ).floor f := by
      rw [GaussStructure.fract, sub_eq_zero] at hm; exact hm
    rw [hf]; exact isRat_floor f
  | succ n ih =>
    intro f hm
    rw [gaussIter_succ] at hm
    exact isRat_of_isRat_gauss (ih _ hm)

/-- **Construction 2.5 (termination ⇒ rationality).**  If the formal continued fraction
of `f ∈ Q((t))` terminates, then `f` is a rational function `f ∈ Q(t)`. -/
theorem terminates_isRat {f : ℚ⸨X⸩} (h : Terminates f) : IsRat f := by
  obtain ⟨m, hm⟩ := h
  exact fract_gaussIter_zero_isRat m f hm

/-- When `g` has nonpositive `t`-adic order, its formal floor has *exactly* the same
order (the leading, most-negative-exponent, term is kept by the polynomial-part
truncation). -/
theorem order_floor_eq_of_order_nonpos {g : ℚ⸨X⸩} (hg : g ≠ 0) (h : g.order ≤ 0) :
    ((fieldLaurentGauss ℚ).floor g).order = g.order := by
  have hcoeff_order : ((fieldLaurentGauss ℚ).floor g).coeff g.order = g.coeff g.order := by
    simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT]
    rw [if_pos (by omega)]
  have hne : g.coeff g.order ≠ 0 := fun hz => hg (coeff_order_eq_zero.mp hz)
  have hfloor_ne : (fieldLaurentGauss ℚ).floor g ≠ 0 := by
    intro hzero; rw [hzero] at hcoeff_order; simp at hcoeff_order; exact hne hcoeff_order.symm
  apply le_antisymm
  · exact order_le_of_coeff_ne_zero (hcoeff_order ▸ hne)
  · rw [HahnSeries.le_order_iff_forall hfloor_ne]
    intro j hj
    simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT]
    have hzero : g.coeff j = 0 := coeff_eq_zero_of_lt_order (by omega)
    split_ifs <;> simp [hzero]

/-- **Construction 2.5 (positive degree at depth ≥ 1).**  Whenever the fractional part of
`G^m f` is nonzero (so the continued fraction does not terminate at depth `m`), the next
formal partial quotient `af_{m+1} = ⌊G^{m+1} f⌋` has `t`-adic order `≤ -1`: it is a
nonconstant polynomial in `t⁻¹`, i.e. it has **positive degree** (as a polynomial in `n`,
for the associated sequence). -/
theorem formalPartialQuotient_order_le_neg_one {f : ℚ⸨X⸩} {m : ℕ}
    (h : (fieldLaurentGauss ℚ).fract (gaussIter m f) ≠ 0) :
    (formalPartialQuotient (m + 1) f).order ≤ -1 := by
  have hord : (gaussIter (m + 1) f).order ≤ -1 := by
    rw [gaussIter_succ']; exact order_gauss_le_neg_one h
  have hne : gaussIter (m + 1) f ≠ 0 := by
    intro hz; rw [hz, HahnSeries.order_zero] at hord; omega
  unfold formalPartialQuotient
  rw [order_floor_eq_of_order_nonpos hne (by omega)]
  exact hord

end QPCF
