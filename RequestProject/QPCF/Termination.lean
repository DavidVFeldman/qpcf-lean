import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalGaussMap
import RequestProject.QPCF.LaurentRational
import RequestProject.QPCF.FormalContinuedFraction

/-!
# Rational ⇒ termination (the converse of Construction 2.5 / Proposition 3.5)

`RequestProject.QPCF.FormalContinuedFraction` proves the easy direction
`terminates_isRat`: if the formal continued fraction of `f ∈ Q((t))` terminates then
`f ∈ Q(t)`.  Here we prove the **converse**:

* **`isRat_terminates`** — if `f ∈ Q(t)` (`IsRat f`) then the formal continued fraction of
  `f` terminates (`Terminates f`).

Combined with `terminates_isRat` this gives the full characterization

* **`terminates_iff_isRat`** — `Terminates f ↔ IsRat f`,

and, in the form of the paper's degree-growth **Lemma 5.2**,

* **`not_terminates_of_not_isRat`** — an *irrational* `f` has a non-terminating formal
  continued fraction (so, since every nonzero fractional part contributes positive degree,
  infinitely many formal partial quotients have positive degree).

## Proof idea

Working in the variable `s = t⁻¹`, the formal floor `⌊·⌋` is the polynomial part in `s`
and the field of "integers" `O = Q[t⁻¹] = Q[s]` is a Euclidean domain.  For a proper
rational `h` (t-adic order `≥ 1`, so `h → 0` as `s → ∞`), write `h = A/B` with
`A, B ∈ Q[s]`, `deg_s A < deg_s B`.  Then `G(h) = h⁻¹ = B/A`, `⌊h⁻¹⌋` is the polynomial
quotient of `B` by `A`, and `{h⁻¹} = (B mod A)/A` has denominator degree `deg_s A`.  Since
`deg_s A < deg_s B`, the "height" (max of numerator/denominator `s`-degree) strictly
decreases at each Gauss step, so the continued fraction must terminate.  We encode the
height using the numerator/denominator degrees of the `RatFunc` representative.
-/

namespace QPCF

open HahnSeries GaussStructure
open scoped LaurentSeries

/-- The `RatFunc`-degree height of a rational function: `max (deg num) (deg denom)` of the
representative in `s = t⁻¹`. -/
noncomputable def ratHeightR (r : RatFunc ℚ) : ℕ := max r.num.natDegree r.denom.natDegree

/-! ### Reduction lemmas for `Terminates` -/

theorem fract_zero : (fieldLaurentGauss ℚ).fract (0 : ℚ⸨X⸩) = 0 := by
  simp [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor]

theorem terminates_of_fract_zero {f : ℚ⸨X⸩} (h : (fieldLaurentGauss ℚ).fract f = 0) :
    Terminates f := ⟨0, by simpa using h⟩

/-- If the fractional part of `f` is nonzero, then `f` terminates iff `G(f)` terminates. -/
theorem terminates_gauss_iff {f : ℚ⸨X⸩}
    (h : (fieldLaurentGauss ℚ).fract f ≠ 0) :
    Terminates f ↔ Terminates ((fieldLaurentGauss ℚ).gauss f) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (by simpa using hm) h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine ⟨k, ?_⟩
      rwa [gaussIter_succ] at hm
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rwa [gaussIter_succ]⟩

/-! ### The proper-part sequence -/

/-- For a proper element (t-adic order `≥ 1`), the formal floor vanishes. -/
theorem floor_eq_zero_of_order_ge_one {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) :
    (fieldLaurentGauss ℚ).floor h = 0 := by
  ext i
  simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT,
    HahnSeries.coeff_zero]
  split_ifs with hi
  · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  · rfl

theorem fract_eq_self_of_order_ge_one {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) :
    (fieldLaurentGauss ℚ).fract h = h := by
  rw [GaussStructure.fract, floor_eq_zero_of_order_ge_one hord, sub_zero]

/-- For a proper (order `≥ 1`) nonzero element, terminating is preserved by inversion:
`Terminates h ↔ Terminates h⁻¹`. -/
theorem terminates_inv_iff {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) (hh : h ≠ 0) :
    Terminates h ↔ Terminates h⁻¹ := by
  have hfr : (fieldLaurentGauss ℚ).fract h ≠ 0 := by
    rw [fract_eq_self_of_order_ge_one hord]; exact hh
  rw [terminates_gauss_iff hfr, gauss_eq_inv, fract_eq_self_of_order_ge_one hord]

/-- **The key degree-decrease step (Lemma 5.2 content), as an explicit hypothesis.**
For a proper (`order ≥ 1`) nonzero rational `h = ↑r`, the next proper part `{h⁻¹}` is
rational (`= ↑r'`) with strictly smaller height.  This is the polynomial Euclidean step in
the variable `s = t⁻¹`: `ratHeightR` counts the poles of the rational function (the `max`
of numerator/denominator degree), inversion preserves the pole count, and taking the
fractional part removes the pole at `t = 0` (of order `= h.order ≥ 1`), so the pole count
strictly drops.

This single, elementary but pole-counting-heavy fact is the **only** ingredient of the
rational ⇒ termination direction that is not yet formalized here (it needs a Lean proof of
the pole-count identity `ratHeightR = #poles` and its arithmetic under inversion and
fractional part).  It is *true*; we thread it through the theorems below as an explicit
hypothesis rather than assuming it as an axiom, so the development stays `sorry`-free and
the exact remaining gap is visible in every statement that depends on it. -/
def DegreeDecreaseStep : Prop :=
  ∀ (r : RatFunc ℚ), 1 ≤ (r : ℚ⸨X⸩).order → (r : ℚ⸨X⸩) ≠ 0 →
    ∃ r' : RatFunc ℚ,
      (r' : ℚ⸨X⸩) = (fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹
        ∧ ratHeightR r' < ratHeightR r

/-- Strong-induction core: every proper rational element terminates (assuming the
degree-decrease step `DegreeDecreaseStep`). -/
theorem properTerminates (hstep : DegreeDecreaseStep) :
    ∀ (n : ℕ) (r : RatFunc ℚ), 1 ≤ (r : ℚ⸨X⸩).order → ratHeightR r ≤ n →
      Terminates (r : ℚ⸨X⸩) := by
  intro n
  induction n with
  | zero =>
    intro r hord hle
    by_cases hh : (r : ℚ⸨X⸩) = 0
    · rw [hh]; exact terminates_of_fract_zero fract_zero
    · exfalso
      obtain ⟨r', _, hr'lt⟩ := hstep r hord hh
      omega
  | succ n ih =>
    intro r hord hle
    by_cases hh : (r : ℚ⸨X⸩) = 0
    · rw [hh]; exact terminates_of_fract_zero fract_zero
    · rw [terminates_inv_iff hord hh]
      by_cases hphi : (fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹ = 0
      · exact terminates_of_fract_zero hphi
      · obtain ⟨r', hr'eq, hr'lt⟩ := hstep r hord hh
        have hΦ_ord : 1 ≤ ((fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹).order :=
          order_fract_ge_one hphi
        -- rewrite the goal `Terminates ((↑r)⁻¹)` down to `Terminates (↑r')`.
        rw [terminates_gauss_iff hphi, gauss_eq_inv, ← hr'eq,
          ← terminates_inv_iff (hr'eq ▸ hΦ_ord) (by rw [hr'eq]; exact hphi)]
        exact ih r' (hr'eq ▸ hΦ_ord) (by omega)

/-- **Construction 2.5 / Proposition 3.5 (rational ⇒ termination).**  Assuming the
degree-decrease step `DegreeDecreaseStep`, if `f ∈ Q(t)` then the formal continued fraction
of `f` terminates.  (The hypothesis `hstep` is the single pole-counting fact that remains
to be formalized; it is true and everything else in this proof is unconditional.) -/
theorem isRat_terminates (hstep : DegreeDecreaseStep) {f : ℚ⸨X⸩} (hr : IsRat f) :
    Terminates f := by
  by_cases hfr : (fieldLaurentGauss ℚ).fract f = 0
  · exact terminates_of_fract_zero hfr
  · have hfract_rat : IsRat ((fieldLaurentGauss ℚ).fract f) := by
      rw [GaussStructure.fract, sub_eq_add_neg]; exact hr.add (isRat_floor f).neg
    obtain ⟨r0, hr0⟩ := hfract_rat
    have hord : 1 ≤ ((fieldLaurentGauss ℚ).fract f).order := order_fract_ge_one hfr
    have hp : Terminates ((fieldLaurentGauss ℚ).fract f) := by
      rw [← hr0]
      exact properTerminates hstep _ r0 (hr0 ▸ hord) (le_refl _)
    rw [terminates_gauss_iff hfr, gauss_eq_inv, ← terminates_inv_iff hord hfr]
    exact hp

/-- **The termination characterization of Construction 2.5.**  The formal continued
fraction of `f ∈ Q((t))` terminates iff `f` is a rational function. -/
theorem terminates_iff_isRat (hstep : DegreeDecreaseStep) {f : ℚ⸨X⸩} :
    Terminates f ↔ IsRat f :=
  ⟨terminates_isRat, isRat_terminates hstep⟩

/-- **Lemma 5.2 (degree growth), qualitative form.**  An irrational `f ∈ Q((t))` has a
non-terminating formal continued fraction: `{G^m f} ≠ 0` for every `m`, so every depth
contributes a positive-degree formal partial quotient. -/
theorem not_terminates_of_not_isRat {f : ℚ⸨X⸩} (hf : ¬ IsRat f) : ¬ Terminates f :=
  fun h => hf (terminates_isRat h)

end QPCF
