import Mathlib
import RequestProject.QPCF.GaussStructure

/-!
# The formal Laurent-series Gauss structure over an arbitrary field (Examples 9.4, 9.7)

`RequestProject.QPCF.GaussExamples` builds the Gauss structure on `Q((t))` concretely.
Here we record the *same* construction over an arbitrary field `K`, which the paper uses
in two of its examples:

* **Example 9.4 (Formal Laurent series).**  `K = ℚ` gives the formal Gauss map of
  Section 2 on `Q((t))`.
* **Example 9.7 (p-adic Laurent series).**  `K = ℚ_[p]` gives the non-Archimedean Gauss
  structure on `Q_p((t))`, showing the framework is not restricted to the rational
  setting.

The integer subring is `K[t⁻¹]` (Laurent series supported on nonpositive exponents) and
the floor is the *polynomial part* — the truncation keeping the coefficients of
exponent `≤ 0`.
-/

namespace QPCF

open HahnSeries

variable (K : Type*) [Field K]

/-- A Laurent series over `K` is a *polynomial in `t⁻¹`* exactly when all its
coefficients at positive exponents vanish. -/
def IsPolyPartField (f : LaurentSeries K) : Prop := ∀ i : ℤ, 0 < i → f.coeff i = 0

variable {K}

theorem isPolyPartField_zero : IsPolyPartField K (0 : LaurentSeries K) := by
  intro i _; simp

theorem isPolyPartField_one : IsPolyPartField K (1 : LaurentSeries K) := by
  intro i hi; by_cases hi' : i = 0 <;> simp_all

theorem isPolyPartField_add {f g : LaurentSeries K}
    (hf : IsPolyPartField K f) (hg : IsPolyPartField K g) : IsPolyPartField K (f + g) := by
  intro i hi; simp [hf i hi, hg i hi]

theorem isPolyPartField_neg {f : LaurentSeries K} (hf : IsPolyPartField K f) :
    IsPolyPartField K (-f) := by
  intro i hi; simp [hf i hi]

theorem isPolyPartField_mul {f g : LaurentSeries K}
    (hf : IsPolyPartField K f) (hg : IsPolyPartField K g) : IsPolyPartField K (f * g) := by
  intro i hi
  rw [HahnSeries.coeff_mul, Finset.sum_eq_zero]
  simp_all [Finset.mem_addAntidiagonal]
  intro a b ha hb hab; have := hf a; have := hg b; simp_all [IsPolyPartField]
  grind

variable (K) in
/-- The integer subring `K[t⁻¹]` of `K((t))`. -/
def fieldLaurentIntSubring : Subring (LaurentSeries K) where
  carrier := {f | IsPolyPartField K f}
  zero_mem' := isPolyPartField_zero
  one_mem' := isPolyPartField_one
  add_mem' := isPolyPartField_add
  neg_mem' := isPolyPartField_neg
  mul_mem' := isPolyPartField_mul

/-- The formal floor on `K((t))`: the polynomial part, i.e. the truncation keeping the
coefficients of nonpositive exponent. -/
noncomputable def fieldLaurentFloor (f : LaurentSeries K) : LaurentSeries K :=
  HahnSeries.truncLT (1 : ℤ) f

theorem fieldLaurentFloor_mem (f : LaurentSeries K) :
    IsPolyPartField K (fieldLaurentFloor f) := by
  intro i hi
  simp [fieldLaurentFloor, HahnSeries.coeff_truncLT]
  grind

theorem fieldLaurentFloor_eq_self (f : LaurentSeries K) (hf : IsPolyPartField K f) :
    fieldLaurentFloor f = f := by
  ext i; simp [fieldLaurentFloor]; exact fun hi => (hf i (by linarith)).symm

variable (K) in
/-- **Examples 9.4 / 9.7.**  The formal Laurent-series Gauss structure over any field `K`:
`(K((t)), K[t⁻¹], polynomial part, G)`. -/
noncomputable def fieldLaurentGauss : GaussStructure (LaurentSeries K) where
  O := fieldLaurentIntSubring K
  floor := fieldLaurentFloor
  floor_mem := fieldLaurentFloor_mem
  floor_eq_self := fieldLaurentFloor_eq_self

/-- **Example 9.7 (p-adic Laurent series).**  The non-Archimedean Gauss structure on
`Q_p((t))`. -/
noncomputable def padicLaurentGauss (p : ℕ) [Fact p.Prime] :
    GaussStructure (LaurentSeries ℚ_[p]) :=
  fieldLaurentGauss ℚ_[p]

end QPCF
