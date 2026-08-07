import Mathlib
import RequestProject.QPCF.FieldLaurentGauss

/-!
# Valuation behaviour of the formal Gauss map (Section 2.2, Construction 2.5)

This file records the basic `t`-adic valuation ("order") behaviour of the formal Gauss
map `G` on `K((t))` from `RequestProject.QPCF.FieldLaurentGauss`, which underlies
Construction 2.5 (the formal continued fraction) and Lemma 5.1.

For `f ∈ K((t))`:

* `fract_coeff` : the formal fractional part `{f} = f - ⌊f⌋` keeps exactly the coefficients
  of *positive* exponent (it is the "small" part).
* `order_fract_ge_one` : hence, when nonzero, `{f}` has `t`-adic order `≥ 1` (it is `O(t)`).
* `gauss_eq_inv` : the Gauss map is genuine inversion of the fractional part,
  `G(f) = {f}⁻¹`, when `{f} ≠ 0`.
* `order_gauss_le_neg_one` / `order_gauss_eq` : therefore `G(f)` has order
  `= -order({f}) ≤ -1`; its formal floor is a *nonconstant* polynomial in `t⁻¹`, i.e. the
  next formal partial quotient has **positive degree** `= order({f})`.  This is the
  positivity claim of Construction 2.5 (formal partial quotients at depth `≥ 1` take
  positive-degree/positive-integer values).
-/

namespace QPCF

open HahnSeries GaussStructure

variable {K : Type*} [Field K]

/-- The `t`-adic order of an inverse is the negative of the order (in the field
`K((t))`). -/
theorem order_inv_eq {g : LaurentSeries K} (hg : g ≠ 0) : g⁻¹.order = -g.order := by
  have h1 : (g * g⁻¹).order = g.order + g⁻¹.order := order_mul hg (by simpa using hg)
  rw [mul_inv_cancel₀ hg, HahnSeries.order_one] at h1
  omega

/-- The formal fractional part `{f}` keeps exactly the positive-exponent coefficients of
`f`: `{f}.coeff i = 0` for `i ≤ 0` and `= f.coeff i` for `i ≥ 1`. -/
theorem fract_coeff (f : LaurentSeries K) :
    ((fieldLaurentGauss K).fract f).coeff = fun i => if i < 1 then 0 else f.coeff i := by
  funext i
  simp only [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_sub,
    HahnSeries.coeff_truncLT]
  split_ifs <;> ring

/-- **Construction 2.5 (smallness of the fractional part).**  When nonzero, the formal
fractional part `{f}` has `t`-adic order `≥ 1`, i.e. `{f} = O(t)`. -/
theorem order_fract_ge_one {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    1 ≤ ((fieldLaurentGauss K).fract f).order := by
  rw [HahnSeries.le_order_iff_forall h]
  intro j hj
  simp only [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_sub,
    HahnSeries.coeff_truncLT]
  rw [if_pos hj]; ring

/-- The Gauss map is genuine inversion of the fractional part. -/
theorem gauss_eq_inv (f : LaurentSeries K) :
    (fieldLaurentGauss K).gauss f = ((fieldLaurentGauss K).fract f)⁻¹ := by
  rw [GaussStructure.gauss, Ring.inverse_eq_inv']

/-- **Construction 2.5 (positive degree at depth ≥ 1).**  When `{f} ≠ 0`, the Gauss image
`G(f) = {f}⁻¹` has `t`-adic order `= -order({f})`. -/
theorem order_gauss_eq {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    ((fieldLaurentGauss K).gauss f).order = -((fieldLaurentGauss K).fract f).order := by
  rw [gauss_eq_inv, order_inv_eq h]

/-- **Construction 2.5.**  When `{f} ≠ 0`, the Gauss image `G(f)` has order `≤ -1`: its
polynomial part (the next formal partial quotient) is a nonconstant polynomial in `t⁻¹`,
i.e. it has positive degree. -/
theorem order_gauss_le_neg_one {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    ((fieldLaurentGauss K).gauss f).order ≤ -1 := by
  rw [order_gauss_eq h]
  have := order_fract_ge_one h
  omega

end QPCF
