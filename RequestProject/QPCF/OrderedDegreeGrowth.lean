import Mathlib
import RequestProject.QPCF.OrderedFloor
import RequestProject.QPCF.Lemma52

/-!
# Ordered-floor degree growth (Lemma 5.2 for the correct formal floor)

`RequestProject.QPCF.Lemma52` proves **Lemma 5.2** (infinitely many positive-degree formal
partial quotients, for an irrational governing series) for the *naive* arithmetic Gauss map
`agaussG`.  As documented in `RequestProject.QPCF.Section7Corrected`, the naive floor is not
the paper's formal floor (Definition 2.4); the correct one is the ordered floor `ofloorG`
(`RequestProject.QPCF.OrderedFloor`).  This file transports Lemma 5.2 to the **ordered** Gauss
map `ogaussG`:

  `ogaussG_order_infinitely_neg` — for irrational `L`, there are arbitrarily large depths `J`
  with `(ogaussG^[J] L).order < 0` (i.e. the `J`-th *ordered* formal partial quotient has
  positive degree).

The proof reduces to the already-proved arithmetic statement (`edeg_infinitely_pos`).  The
key observation is that in an all-`order ≥ 0` run the ordered map cannot perform a
sign-correction (a correction would create a pole two steps later, `ocorr_forces_pole`), so on
such a run the ordered map coincides with the arithmetic map
(`ogaussG_iterate_eq_agaussG_phase`).  Hence an infinite `order ≥ 0` tail would make the
arithmetic map's tail rational, contradicting irrationality.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries

/-- Away from a sign-correction, the ordered floor is the naive arithmetic floor. -/
theorem ofloorG_eq_afloorG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ofloorG F = afloorG F := by
  unfold ofloorG afloorG
  rw [if_neg h]

/-- Away from a sign-correction, the ordered fractional part is the naive one. -/
theorem ofractG_eq_afractG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ofractG F = afractG F := by
  unfold ofractG afractG
  rw [ofloorG_eq_afloorG_of_not_ocorr h]

/-- Away from a sign-correction, the ordered Gauss map is the naive arithmetic Gauss map. -/
theorem ogaussG_eq_agaussG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ogaussG F = agaussG F := by
  unfold ogaussG agaussG
  rw [ofractG_eq_afractG_of_not_ocorr h]

/-
**A sign-correction forces a pole two steps later.**  If `g` has nonnegative `t`-adic
order and the ordered floor performs a correction at `g` (`ocorr g`), then
`ogaussG (ogaussG g)` has negative order.  (After the correction the ordered fractional part
is `1 + P` with `P` of positive order and negative leading coefficient; its inverse `h` has
constant term `1` and positive-exponent tail with *positive* leading coefficient, so `{h}`
has order `≥ 1`, whence `ogaussG h = {h}⁻¹` has negative order.)
-/
set_option maxHeartbeats 1600000 in
theorem ocorr_forces_pole {g : ℚ⸨X⸩} (hord : 0 ≤ g.order) (hcorr : ocorr g) :
    (ogaussG (ogaussG g)).order < 0 := by
  -- Since ocorr g, we have `ofractG g = 1 + P` for some `P` with `P.order ≥ 1` and `P.leadingCoeff < 0`.
  obtain ⟨P, hP⟩ : ∃ P : ℚ⸨X⸩, ofractG g = 1 + P ∧ 1 ≤ P.order ∧ P.leadingCoeff < 0 := by
    have hP : ofractG g = 1 + (g - HahnSeries.truncLT 1 g) := by
      unfold ocorr at hcorr;
      have h_ofractG : ofractG g = g - (HahnSeries.truncLT (0 : ℤ) g + HahnSeries.C (⌊g.coeff 0⌋ - 1 : ℚ)) := by
        unfold ofractG ofloorG;
        rw [ if_pos ];
        exact ⟨ hcorr.1, hcorr.2 ⟩;
      convert h_ofractG using 1;
      ext i; by_cases hi : i = 0 <;> simp +decide [ hi, HahnSeries.coeff_truncLT ] ; ring;
      · erw [ HahnSeries.coeff_single ] ; norm_num;
        linarith;
      · split_ifs <;> norm_num [ HahnSeries.coeff_single ];
        · erw [ HahnSeries.coeff_single ] ; norm_num [ hi ];
        · omega;
        · linarith;
        · erw [ HahnSeries.coeff_single ];
          lia;
    refine' ⟨ _, hP, _, _ ⟩;
    · by_cases h : g - HahnSeries.truncLT 1 g = 0;
      · unfold ocorr at hcorr; aesop;
      · have hP_order : ∀ i : ℤ, i < 1 → (g - HahnSeries.truncLT 1 g).coeff i = 0 := by
          intro i hi; rw [ HahnSeries.coeff_sub, HahnSeries.coeff_truncLT ] ; aesop;
        exact le_of_not_gt fun h' => by have := hP_order _ h'; exact absurd this ( HahnSeries.coeff_order_ne_zero h ) ;
    · exact hcorr.2;
  -- Since `ofractG g = 1 + P`, we have `ogaussG g = (1 + P)⁻¹`.
  have h_ogaussG_g : ogaussG g = (1 + P)⁻¹ := by
    rw [ ← hP.1, ogaussG ];
  -- Since `ogaussG g = (1 + P)⁻¹`, we have `h := ogaussG g = (1 + P)⁻¹`.
  set h : ℚ⸨X⸩ := (1 + P)⁻¹;
  have hh : ogaussG g = h := by
    exact h_ogaussG_g;
  have hh_order : h.order = 0 := by
    have hh_order : h.order = -(1 + P).order := by
      apply order_laurent_inv;
      intro H; simp_all +decide [ add_eq_zero_iff_eq_neg ] ;
      norm_num [ show P = -1 by linear_combination' H ] at hP;
    have hh_order : (1 + P).order = 0 := by
      have hh_order : (1 + P).coeff 0 = 1 := by
        have hh_order : P.coeff 0 = 0 := by
          exact not_not.mp fun h => by have := hP.2.1; exact absurd this (by
          exact not_le_of_gt ( lt_of_le_of_lt ( HahnSeries.order_le_of_coeff_ne_zero h ) ( by norm_num ) ));
        simp [hh_order];
      have hh_order : (1 + P).order ≤ 0 := by
        exact HahnSeries.order_le_of_coeff_ne_zero ( by aesop );
      have hh_order : (1 + P).order ≥ 0 := by
        have hh_order : (1 + P).order = (ofractG g).order := by
          rw [hP.left]
        exact hh_order.symm ▸ ofractG_order_nonneg g;
      exact le_antisymm ‹_› ‹_›;
    aesop;
  have hh_coeff : h.coeff 0 = 1 := by
    have hh_coeff : h.leadingCoeff * (1 + P).leadingCoeff = 1 := by
      have hh_coeff : h * (1 + P) = 1 := by
        rw [ inv_mul_cancel₀ ];
        intro H; simp_all +decide [ ofractG ] ;
        norm_num [ show P = -1 by linear_combination' H ] at *;
      rw [ ← HahnSeries.leadingCoeff_mul, hh_coeff, HahnSeries.leadingCoeff_one ];
    have hh_coeff : (1 + P).coeff 0 = 1 := by
      have hh_coeff : P.coeff 0 = 0 := by
        exact not_not.mp fun h => by
          have := hP.2.1
          exact absurd this (not_le_of_gt (lt_of_le_of_lt
            (HahnSeries.order_le_of_coeff_ne_zero h) (by norm_num)))
      simp [hh_coeff];
    have h1P_ne : (1 + P) ≠ 0 := by
      intro H; rw [H] at hh_coeff; simp at hh_coeff
    have hord1P : (1 + P).order = 0 := by
      have hinv : (1 + P)⁻¹.order = -(1 + P).order := order_laurent_inv (1 + P) h1P_ne
      rw [show (1 + P)⁻¹ = h from rfl, hh_order] at hinv
      linarith
    have hlcP : (1 + P).leadingCoeff = 1 := by
      rw [HahnSeries.leadingCoeff_eq, hord1P]; exact hh_coeff
    have hmul : h * (1 + P) = 1 := inv_mul_cancel₀ h1P_ne
    have hlch : h.leadingCoeff = 1 := by
      have hcong := congrArg HahnSeries.leadingCoeff hmul
      rw [HahnSeries.leadingCoeff_mul, hlcP, mul_one, HahnSeries.leadingCoeff_one] at hcong
      exact hcong
    rw [HahnSeries.leadingCoeff_eq, hh_order] at hlch
    exact hlch
  have hh_ne_zero : h ≠ 0 := by
    aesop;
  have hh_minus_one_order : 1 ≤ (h - 1).order := by
    have hh_minus_one_order : (h - 1) = -P * h := by
      grind;
    rw [ hh_minus_one_order, order_mul_eq ] <;> aesop;
  have hh_minus_one_ne_zero : h - 1 ≠ 0 := by
    intro H; simp_all +decide [ sub_eq_iff_eq_add ] ;;
  have hh_minus_one_leadingCoeff_pos : 0 < (h - 1).leadingCoeff := by
    have hh_minus_one_leadingCoeff_pos : (h - 1).leadingCoeff = (-P.leadingCoeff) * ((1 + P)⁻¹).leadingCoeff := by
      have hh_minus_one_leadingCoeff_pos : (h - 1) = (-P) * (1 + P)⁻¹ := by
        grind;
      rw [hh_minus_one_leadingCoeff_pos];
      rw [HahnSeries.leadingCoeff_mul];
      rw [ HahnSeries.leadingCoeff_neg ];
    have hh_minus_one_leadingCoeff_pos : (1 + P).leadingCoeff = 1 := by
      grind +suggestions;
    have hh_minus_one_leadingCoeff_pos : (1 + P) * (1 + P)⁻¹ = 1 := by
      grind +splitImp;
    replace hh_minus_one_leadingCoeff_pos := congr_arg leadingCoeff hh_minus_one_leadingCoeff_pos ; simp_all +decide [ HahnSeries.leadingCoeff_mul ];
  have hh_minus_one_leadingCoeff_pos : ¬ ocorr h := by
    unfold ocorr; simp_all +decide [ HahnSeries.truncLT ] ;
    convert hh_minus_one_leadingCoeff_pos.le using 1;
    congr! 2;
    ext i; by_cases hi : i = 0 <;> simp_all +decide [ HahnSeries.coeff_one ] ;
    grind +suggestions;
  have hh_minus_one_leadingCoeff_pos : ogaussG h = (h - 1)⁻¹ := by
    have hh_minus_one_leadingCoeff_pos : ofloorG h = 1 := by
      convert ofloorG_eq_afloorG_of_not_ocorr hh_minus_one_leadingCoeff_pos using 1;
      rw [ afloorG_eq_C_of_order_nonneg ] <;> aesop;
    exact hh_minus_one_leadingCoeff_pos ▸ rfl;
  rw [ hh, hh_minus_one_leadingCoeff_pos, order_laurent_inv ] <;> aesop

/-- On an all-`order ≥ 0` run starting at depth `N`, no sign-correction occurs. -/
theorem ordered_not_ocorr_in_phase {L : ℚ⸨X⸩} {N : ℕ}
    (H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order) :
    ∀ J, N ≤ J → ¬ ocorr (ogaussG^[J] L) := by
  intro J hJ hcorr
  have hpole : (ogaussG (ogaussG (ogaussG^[J] L))).order < 0 :=
    ocorr_forces_pole (H J hJ) hcorr
  have : ogaussG (ogaussG (ogaussG^[J] L)) = ogaussG^[J + 2] L := by
    rw [show J + 2 = J + 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  rw [this] at hpole
  exact absurd (H (J + 2) (by omega)) (by simpa using not_le.mpr hpole)

/-- On an all-`order ≥ 0` run starting at depth `N`, the ordered iterates coincide with the
arithmetic iterates of the depth-`N` value. -/
theorem ogaussG_iterate_eq_agaussG_phase {L : ℚ⸨X⸩} {N : ℕ}
    (H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order) :
    ∀ L' : ℕ, ogaussG^[N + L'] L = agaussG^[L'] (ogaussG^[N] L) := by
  intro L'
  induction' L' with L' ih
  · simp
  · rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      ← ih, ogaussG_eq_agaussG_of_not_ocorr
        (ordered_not_ocorr_in_phase H (N + L') (Nat.le_add_right _ _))]

/-- **Lemma 5.2 for the ordered floor.**  For an irrational `L`, there are arbitrarily large
depths `J` at which the ordered formal complete quotient `Gᴶ L` has negative `t`-adic order
(equivalently, the `J`-th ordered formal partial quotient has positive degree). -/
theorem ogaussG_order_infinitely_neg {L : ℚ⸨X⸩} (hL : ¬ IsRat L) :
    ∀ N : ℕ, ∃ J, N ≤ J ∧ (ogaussG^[J] L).order < 0 := by
  intro N
  by_contra hcon
  push_neg at hcon
  -- All iterates from `N` on have nonnegative order.
  have H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order := fun J hJ => hcon J hJ
  -- The depth-`N` value is irrational.
  have hgN : ¬ IsRat (ogaussG^[N] L) := fun h => hL (isRat_of_ogaussG_iterate N h)
  -- Arithmetic degree growth for the depth-`N` value gives an arithmetic pole.
  obtain ⟨j, _, hj⟩ := edeg_infinitely_pos hgN 0
  have hjneg : (agaussG^[j] (ogaussG^[N] L)).order < 0 := edeg_pos_iff.mp hj
  -- Transport it to an ordered pole at depth `N + j`, contradicting `H`.
  rw [← ogaussG_iterate_eq_agaussG_phase H j] at hjneg
  exact absurd (H (N + j) (Nat.le_add_right _ _)) (not_le.mpr hjneg)

end QPCF