import Forward.Part2Obstruction
import Forward.Part3Final
import RequestProject.QPCF.Section6
import RequestProject.QPCF.Example12

/-!
# Verification sweep

Independent certified statements from the final verification sweep.  This file begins
with Group A's explicit refutation of the naive Laurent polynomial-part floor.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- The genuine expansion of the reciprocals of `1/2 - 1/n`. -/
noncomputable def sweepCorrectGaussSeries : ℚ⸨X⸩ :=
  finiteDepthCounterexampleSeries⁻¹

/-- A rational representative of `2/(1-2/n)` (values at its exceptional denominator
zero are irrelevant to governance). -/
noncomputable def sweepCorrectGaussSeq (n : ℕ) : ℝ :=
  (((2 * (Polynomial.X : Polynomial ℚ)).eval (n : ℚ) : ℚ) : ℝ) /
    ((((Polynomial.X : Polynomial ℚ) - 2).eval (n : ℚ) : ℚ) : ℝ)

/-
The corrected reciprocal series is exactly `2/(1-2t)`.
-/
theorem sweepCorrectGaussSeries_eq_ratExpansion :
    sweepCorrectGaussSeries =
      polyExpansion (2 * (Polynomial.X : Polynomial ℚ)) *
        (polyExpansion ((Polynomial.X : Polynomial ℚ) - 2))⁻¹ := by
  convert congr_arg _ ( finiteDepthCounterexampleSeries_eq_ratExpansion ) using 1;
  rw [ mul_inv_rev, inv_inv ]

/-
The rational reciprocal sequence is governed by `2/(1-2t)`.
-/
theorem sweepCorrectGauss_governs :
    Governs sweepCorrectGaussSeries sweepCorrectGaussSeq := by
  rw [ sweepCorrectGaussSeries_eq_ratExpansion ];
  convert ratSeq_governs_expansion ( 2 * Polynomial.X ) ( Polynomial.X - 2 ) ( by exact ne_of_apply_ne ( Polynomial.eval 0 ) ( by norm_num ) ) using 1

/-
For all sufficiently large indices, the packaged rational sequence is the real
Gauss reciprocal `1 / {1/2 - 1/n}`.
-/
theorem sweepCorrectGaussSeq_eventually_realGauss :
    ∀ᶠ n : ℕ in atTop,
      sweepCorrectGaussSeq n = (realGauss.gauss (finiteDepthCounterexampleSeq n)) := by
  refine' Filter.eventually_atTop.mpr ⟨ 8, fun n hn => _ ⟩;
  unfold sweepCorrectGaussSeq finiteDepthCounterexampleSeq realGauss;
  unfold GaussStructure.gauss; norm_num [ show n ≠ 0 by linarith ] ; ring;
  unfold GaussStructure.fract; norm_num [ show ⌊ ( 1 / 2 : ℝ ) - ( n : ℝ ) ⁻¹⌋ = 0 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ], by norm_num; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] ⟩ ] ; ring;
  field_simp;
  ring

/-
The naive polynomial-part fractional datum for `1/2-t` is `-t`.
-/
theorem sweepNaiveFract_eq :
    (fieldLaurentGauss ℚ).fract finiteDepthCounterexampleSeries =
      -(HahnSeries.single 1 1 : ℚ⸨X⸩) := by
  unfold QPCF.fieldLaurentGauss;
  unfold QPCF.fieldLaurentFloor; norm_num [ QPCF.finiteDepthCounterexampleSeries ] ;
  unfold GaussStructure.fract; norm_num [ HahnSeries.ext_iff ] ;
  ext; simp [HahnSeries.coeff_truncLT];
  rw [ show ( 2⁻¹ : LaurentSeries ℚ ) = ( single 0 ( 1 / 2 : ℚ ) ) by
        erw [ show ( 2 : LaurentSeries ℚ ) = ( single 0 2 ) by rfl ] ; ext ; norm_num ] ; norm_num [ HahnSeries.coeff_single ] ; aesop

/-
Consequently its naive formal Gauss step is `-t⁻¹`, not `2/(1-2t)`.
-/
theorem sweepNaiveGauss_eq :
    (fieldLaurentGauss ℚ).gauss finiteDepthCounterexampleSeries =
      -(HahnSeries.single (-1) 1 : ℚ⸨X⸩) := by
  -- By definition of `GaussStructure.gauss`, we have `GaussStructure.gauss finiteDepthCounterexampleSeries = (fieldLaurentGauss ℚ).fract finiteDepthCounterexampleSeries⁻¹`.
  simp [GaussStructure.gauss];
  convert congr_arg ( fun x : ℚ⸨X⸩ => x⁻¹ ) QPCF.sweepNaiveFract_eq using 1 ; ring;
  rw [ HahnSeries.inv_single ] ; norm_num

/-
**Proposition A.1 (naive-floor refutation).**  The reciprocal family has the
expansion `2/(1-2t)`, whereas the naive formal Gauss step is `-t⁻¹`, and the two
series differ.  The eventual equality records that this is genuinely the real Gauss
transform of the original sequence, not merely a formal algebraic comparison.
-/
theorem proposition_A_1 :
    Governs sweepCorrectGaussSeries sweepCorrectGaussSeq ∧
    (∀ᶠ n : ℕ in atTop,
      sweepCorrectGaussSeq n = realGauss.gauss (finiteDepthCounterexampleSeq n)) ∧
    sweepCorrectGaussSeries =
      polyExpansion (2 * (Polynomial.X : Polynomial ℚ)) *
        (polyExpansion ((Polynomial.X : Polynomial ℚ) - 2))⁻¹ ∧
    (fieldLaurentGauss ℚ).gauss finiteDepthCounterexampleSeries =
      -(HahnSeries.single (-1) 1 : ℚ⸨X⸩) ∧
    sweepCorrectGaussSeries ≠ (fieldLaurentGauss ℚ).gauss finiteDepthCounterexampleSeries := by
  refine' ⟨ _, _, _, _, _ ⟩;
  · exact sweepCorrectGauss_governs;
  · exact sweepCorrectGaussSeq_eventually_realGauss;
  · exact sweepCorrectGaussSeries_eq_ratExpansion
  · exact sweepNaiveGauss_eq
  · -- By definition of `sweepCorrectGaussSeries`, we know that it is the inverse of `finiteDepthCounterexampleSeries`.
    have h_inv : sweepCorrectGaussSeries = (finiteDepthCounterexampleSeries)⁻¹ := by
      rfl;
    intro h_eq
    have h_inv : finiteDepthCounterexampleSeries⁻¹ = -(HahnSeries.single (-1) 1 : ℚ⸨X⸩) := by
      exact h_inv.symm.trans h_eq |> Eq.trans <| sweepNaiveGauss_eq;
    have h_inv : finiteDepthCounterexampleSeries = -(HahnSeries.single 1 1 : ℚ⸨X⸩) := by
      rw [ ← inv_inv ( finiteDepthCounterexampleSeries ), h_inv ];
      rw [ inv_eq_of_mul_eq_one_right ] ; norm_num [ HahnSeries.ext_iff ];
    unfold finiteDepthCounterexampleSeries at h_inv;
    grind +suggestions

/-
A continuously governed sequence is polynomially bounded.  The order-zero
remainder is polynomially bounded, and compactness supplies one lower order bound for
the family's truncated order-zero sum.
-/
theorem GovC.polyBounded {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (h : GovC F a) : PolyBounded a := by
  obtain ⟨ L, hL ⟩ := order_uniform_bound F;
  -- Since $a$ is GovC $F$, we have that $a(n) - pval (F (ZHat.ofNat n)) 0$ is polynomially bounded.
  have h_remainder : PolyBounded (fun n => a n - pval (F (ZHat.ofNat n)) 0 n) := by
    convert BigOpow.polyBounded ( h 0 ) using 1;
  convert h_remainder.add ( pval_bigOpow_uniform F 0 L hL |> fun h => BigOpow.polyBounded h ) using 1;
  norm_num

/-- **Proposition C.4 (polynomial boundedness of `SCF_TR'`).**  The certified space
equality supplies a governing family, and the preceding order-zero compact bound gives
the requested polynomial growth. -/
theorem proposition_C_polybdd {a : ℕ → ℝ} (ha : a ∈ SCF_TR') : PolyBounded a := by
  rw [SCF_TR'_eq_govGenSubring] at ha
  obtain ⟨F, hF⟩ := ha
  exact hF.polyBounded

/-- **Proposition C.1 (`cos(1/n)`).**  The first three real partial quotients are
exactly the values requested in the sweep (the third eventually). -/
theorem proposition_C_cos :
    (∀ n : ℕ, 1 ≤ n → realPQ 0 (cosSeq n) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → realPQ 1 (cosSeq n) = 1) ∧
    (∀ᶠ n : ℕ in atTop,
      realPQ 2 (cosSeq n) = (2 * (n : ℝ) ^ 2 - 1 : ℝ)) := by
  exact ⟨fun _ hn => realPQ_zero_cos hn, fun _ hn => realPQ_one_cos hn,
    realPQ_two_cos_eq⟩

/-- **Proposition B.1 (bounded degree implies rationality).**  If all formal
partial-quotient degrees after a fixed depth vanish, then the Laurent series is a
rational function.  This is the requested verbatim bounded-degree consequence. -/
theorem proposition_B_bdd {f : ℚ⸨X⸩} {J₀ : ℕ}
    (h : ∀ j, J₀ < j → edeg f j = 0) : IsRat f := by
  by_contra hirr
  obtain ⟨j, hj, hpos⟩ := edeg_infinitely_pos hirr (J₀ + 1)
  have := h j (by omega)
  omega

/-- **Lemma B.4 (uniform sufficient precision).**  This is the paper's quantitative
precision inequality, obtained from the certified compact uniformization theorem. -/
theorem lemma_B_usp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Fa Fb : X → ℚ⸨X⸩)
    (hirrA : ∀ x, ¬ IsRat (Fa x)) (hirrB : ∀ x, ¬ IsRat (Fb x))
    (hlcSum : ∀ j, IsLocallyConstant (fun x => edeg (Fa x + Fb x) j))
    (hlcA : ∀ j, IsLocallyConstant (fun x => edeg (Fa x) j))
    (hlcB : ∀ j, IsLocallyConstant (fun x => edeg (Fb x) j))
    (J : ℕ) :
    ∃ K : ℕ, ∀ x : X,
      2 * edegSum (Fa x + Fb x) J + edeg (Fa x + Fb x) J
        < 2 * min (edegSum (Fa x) K) (edegSum (Fb x) K) :=
  lemma_6_3 Fa Fb hirrA hirrB hlcSum hlcA hlcB J

/-- **Lemma B.3 (Laurent multiplication and cancellation cases).**  A single bundled
statement of valuation additivity, the exact rationality criterion, and both one-sided
rational cancellation implications. -/
theorem lemma_B_mult {f g : ℚ⸨X⸩} (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (f * g).order = f.order + g.order ∧
    (IsRat (f * g) ↔ ∃ r : RatFunc ℚ, g = (r : ℚ⸨X⸩) * f⁻¹) ∧
    (IsRat (f * g) → IsRat g → IsRat f) ∧
    (IsRat (f * g) → IsRat f → IsRat g) := by
  exact ⟨order_mul_eq hf0 hg0, mul_isRat_iff hf0,
    fun hfg hg => isRat_of_mul_right hfg hg hg0,
    fun hfg hf => isRat_of_mul_left hfg hf hf0⟩

end QPCF

#print axioms QPCF.proposition_A_1
#print axioms QPCF.proposition_B_bdd
#print axioms QPCF.lemma_B_mult
#print axioms QPCF.lemma_B_usp
#print axioms QPCF.proposition_C_cos
#print axioms QPCF.proposition_C_polybdd