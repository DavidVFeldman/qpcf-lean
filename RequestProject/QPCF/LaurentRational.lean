import Mathlib

/-!
# Rationality and valuation of formal Laurent series (Lemma 6.2)

This file records the algebraic facts about the field of formal Laurent series `Q((t))`
underlying **Lemma 6.2** of Section 6.2.

* `IsRat f` : `f ∈ Q((t))` is a *rational function of `t`*, i.e. lies in the image of the
  field `Q(t) = RatFunc ℚ` under the canonical embedding `Q(t) ↪ Q((t))`.
* `ratLaurentSubring` : the rational functions form a subfield/subring of `Q((t))`
  (closed under `+`, `*`, `neg`, and containing the constants).
* `IsRat.inv` : the inverse of a rational Laurent series is rational (`Q(t)` is a field).
* **Lemma 6.2 (corrected characterization).** `mul_isRat_iff`: for `f ≠ 0`, the product
  `f * g` is rational *iff* `g = r * f⁻¹` for some `r : RatFunc ℚ` — the precise true form
  of the paper's false biconditional "a product is rational iff both factors are rational".
* **Lemma 6.2 (one-sided cancellation).** `isRat_of_mul_left` / `isRat_of_mul_right`:
  if `f * g` is rational and `g` (resp. `f`) is a *nonzero* rational, then `f` (resp. `g`)
  is rational.  These are the special cases of `mul_isRat_iff` with a rational cofactor.
* `order_mul_eq` : the `t`-adic valuation is additive on nonzero elements
  (`v(f·g) = v(f)+v(g)`), the valuation content of Lemma 6.2(i).

## A correction to the paper

The final sentence of Lemma 6.2 asserts that *"a product of formal Laurent series is
rational iff both factors are rational"*, hence that the product of two irrationals is
irrational.  This is **false**: if `f` is irrational then so is `f⁻¹` (a field is closed
under inverses), yet their product `f · f⁻¹ = 1` is rational.  The precise **true** form of
the intended biconditional is `mul_isRat_iff`: for `f ≠ 0`, the product `f * g` is rational
iff `g` is a rational-function multiple of `f⁻¹`.  From it both the one-sided cancellation
(`isRat_of_mul_left` / `isRat_of_mul_right` — the only form Section 6 actually uses) and the
counterexample follow as special cases.
-/

namespace QPCF

open LaurentSeries HahnSeries

/-- `f ∈ Q((t))` is a *rational function of `t`* when it lies in the image of the
canonical field embedding `Q(t) = RatFunc ℚ ↪ Q((t))`. -/
def IsRat (f : ℚ⸨X⸩) : Prop := ∃ r : RatFunc ℚ, (r : ℚ⸨X⸩) = f

theorem isRat_zero : IsRat 0 := ⟨0, by simp⟩

theorem isRat_one : IsRat 1 := ⟨1, by simp⟩

theorem IsRat.add {f g : ℚ⸨X⸩} (hf : IsRat f) (hg : IsRat g) : IsRat (f + g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by rw [← ha, ← hb]; push_cast; ring⟩

theorem IsRat.mul {f g : ℚ⸨X⸩} (hf : IsRat f) (hg : IsRat g) : IsRat (f * g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a * b, by rw [← ha, ← hb]; push_cast; ring⟩

theorem IsRat.neg {f : ℚ⸨X⸩} (hf : IsRat f) : IsRat (-f) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨-a, by rw [← ha]; push_cast; ring⟩

theorem IsRat.inv {f : ℚ⸨X⸩} (hf : IsRat f) : IsRat f⁻¹ := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a⁻¹, by rw [← ha]; exact map_inv₀ _ a⟩

/-- The rational functions form a subring of `Q((t))`. -/
def ratLaurentSubring : Subring (ℚ⸨X⸩) where
  carrier := {f | IsRat f}
  zero_mem' := isRat_zero
  one_mem' := isRat_one
  add_mem' := IsRat.add
  neg_mem' := IsRat.neg
  mul_mem' := IsRat.mul

/-- **Lemma 6.2 (corrected).**  If `f * g` is rational and `g` is a nonzero rational,
then `f` is rational.  (Contrast the paper's incorrect claim that a product of two
irrationals is always irrational.) -/
theorem isRat_of_mul_right {f g : ℚ⸨X⸩} (hfg : IsRat (f * g)) (hg : IsRat g) (hg0 : g ≠ 0) :
    IsRat f := by
  have : f = (f * g) * g⁻¹ := by field_simp
  rw [this]; exact hfg.mul hg.inv

/-- **Lemma 6.2 (corrected).**  If `f * g` is rational and `f` is a nonzero rational,
then `g` is rational. -/
theorem isRat_of_mul_left {f g : ℚ⸨X⸩} (hfg : IsRat (f * g)) (hf : IsRat f) (hf0 : f ≠ 0) :
    IsRat g := by
  have : g = (f * g) * f⁻¹ := by
    rw [mul_comm f g, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
  rw [this]; exact hfg.mul hf.inv

/-- **Lemma 6.2 (corrected characterization).**  For a *nonzero* Laurent series `f`, the
product `f * g` is rational **iff** the cofactor `g` is a rational-function multiple of
`f⁻¹`.  This is the precise, *true* form of the paper's (false) biconditional "a product
of formal Laurent series is rational iff both factors are rational": the product of two
nonzero series `f, g` is rational exactly when `g ∈ Q(t)·f⁻¹`, the special case `g = f⁻¹`
(`r = 1`) recovering the counterexample `f·f⁻¹ = 1`.  Both one-sided cancellations
(`isRat_of_mul_left`/`_right`) and the closure of `Q(t)` under products are immediate
consequences. -/
theorem mul_isRat_iff {f g : ℚ⸨X⸩} (hf0 : f ≠ 0) :
    IsRat (f * g) ↔ ∃ r : RatFunc ℚ, g = (r : ℚ⸨X⸩) * f⁻¹ := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr]
    rw [mul_comm f g, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [← mul_assoc, mul_comm f (r : ℚ⸨X⸩), mul_assoc, mul_inv_cancel₀ hf0, mul_one]

/-- The precise correction of the paper's sentence "a product of two irrationals is
irrational": for nonzero `f`, the product `f * g` is *irrational* unless `g` is a
rational-function multiple of `f⁻¹`.  In particular a product of two irrationals fails to
be irrational exactly in the reciprocal case, which is why the paper's blanket claim is
false. -/
theorem not_isRat_mul_of_not_reciprocal {f g : ℚ⸨X⸩} (hf0 : f ≠ 0)
    (h : ∀ r : RatFunc ℚ, g ≠ (r : ℚ⸨X⸩) * f⁻¹) : ¬ IsRat (f * g) := by
  rw [mul_isRat_iff hf0]
  rintro ⟨r, hr⟩
  exact h r hr

/-- The paper's claim "the product of two irrationals is irrational" is **false**:
`f` and `f⁻¹` are both irrational whenever `f` is, yet their product is `1`, which is
rational.  This lemma exhibits the counterexample for any irrational `f`. -/
theorem not_irrational_product_irrational {f : ℚ⸨X⸩} (hf0 : f ≠ 0) (hf : ¬ IsRat f) :
    ¬ IsRat f ∧ ¬ IsRat f⁻¹ ∧ IsRat (f * f⁻¹) := by
  refine ⟨hf, ?_, ?_⟩
  · intro h; exact hf (by simpa [inv_inv] using h.inv)
  · rw [mul_inv_cancel₀ hf0]; exact isRat_one

/-- **Lemma 6.2(i) (valuation additivity).**  The `t`-adic valuation `v = order` is
additive on nonzero Laurent series. -/
theorem order_mul_eq {f g : ℚ⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order :=
  HahnSeries.order_mul hf hg

end QPCF
