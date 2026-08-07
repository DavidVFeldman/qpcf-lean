import Mathlib
import RequestProject.QPCF.Lemma52
import RequestProject.QPCF.NonDegeneracy

/-!
# The paper-faithful *ordered* formal floor (Definition 2.4 / Corollary 2.3)

The formalization elsewhere in this development uses a *naive* arithmetic formal floor
`afloorG F = truncLT 0 F + C ⌊F.coeff 0⌋` (`RequestProject.QPCF.Lemma52`), which rounds the
constant term to `⌊·⌋`.  This does **not** match the paper's formal floor of
Definition 2.4 (the quasi-polynomial of Corollary 2.3): when the constant term
`F.coeff 0` is an integer, the paper's floor subtracts `1` if the leading coefficient of
the strictly-positive-exponent tail is **negative** (Corollary 2.3, case `P(n) ∈ ℤ`).

Concretely: `⌊F(n)⌋` is the floor *in the `t`-infinitesimal ordering* of `ℚ((t))` (in which
`t > 0` is infinitesimal), i.e. the unique element `g` of `ℤ + t^{<0}·ℚ[t^{-1}]` with
`0 ≤ F - g < 1` for the ordering "positive ⇔ leading (lowest-order) coefficient positive".
This file introduces that ordered floor `ofloorG`, the ordered fractional part `ofractG`,
and the ordered Gauss map `ogaussG`, and proves the two facts that make the ordered map the
correct one for Theorem 3.6(i):

* `ofractG_order_nonneg` — the ordered fractional part is supported on exponents `≥ 0`;
* `ofractG_leadingCoeff_pos` — when nonzero, the ordered fractional part has a **positive**
  leading coefficient (so it is genuinely in `(0,1)` in the ordering).  This is exactly the
  non-degeneracy that fails for `afloorG`/the field floor on families such as `(1+t)^α`.

The naive `afloorG` differs from `ofloorG` by at most the constant `1`
(`ofloorG_eq_afloorG_or`), which is the source of the off-by-one error documented in
`RequestProject.QPCF.Section7Corrected`.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries

/-- The correction predicate of Corollary 2.3: the constant term is an integer **and** the
strictly-positive-exponent tail has a negative leading coefficient. -/
def ocorr (F : ℚ⸨X⸩) : Prop :=
  F.coeff 0 = (⌊F.coeff 0⌋ : ℚ) ∧ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0

noncomputable instance (F : ℚ⸨X⸩) : Decidable (ocorr F) := Classical.dec _

/-- The **ordered formal floor** (paper Definition 2.4 / Corollary 2.3): keep the
negative-exponent part, and take the integer part of the constant term with the
sign-correction of Corollary 2.3. -/
noncomputable def ofloorG (F : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (0 : ℤ) F +
    HahnSeries.C (if ocorr F then (⌊F.coeff 0⌋ - 1 : ℚ) else (⌊F.coeff 0⌋ : ℚ))

/-- The **ordered fractional part** `{F} = F - ⌊F⌋`. -/
noncomputable def ofractG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - ofloorG F

/-- The **ordered Gauss map** `G(F) = 1/{F}`. -/
noncomputable def ogaussG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (ofractG F)⁻¹

theorem ofloorG_add_ofractG (F : ℚ⸨X⸩) : ofloorG F + ofractG F = F := by
  simp [ofractG]

theorem ofractG_eq_inv_ogaussG (F : ℚ⸨X⸩) : ofractG F = (ogaussG F)⁻¹ := by
  rw [show ogaussG F = (ofractG F)⁻¹ from rfl, inv_inv]

/-- The ordered floor equals the naive arithmetic floor, or that minus `1`. -/
theorem ofloorG_eq_afloorG_or (F : ℚ⸨X⸩) :
    ofloorG F = afloorG F ∨ ofloorG F = afloorG F - HahnSeries.C (1 : ℚ) := by
  unfold ofloorG afloorG
  by_cases h : ocorr F
  · right; simp only [if_pos h]; rw [map_sub, map_one]; ring
  · left; simp only [if_neg h]

/-
The ordered fractional part is supported on nonnegative exponents.
-/
theorem ofractG_order_nonneg (F : ℚ⸨X⸩) : 0 ≤ (ofractG F).order := by
  by_contra h_neg_order;
  obtain ⟨h, hh⟩ : ∃ h : ℤ, (ofractG F).coeff h ≠ 0 ∧ h < 0 := by
    exact ⟨ _, by aesop_cat, lt_of_not_ge h_neg_order ⟩;
  unfold ofractG at hh; simp_all +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_truncLT ] ;
  unfold ofloorG at hh; simp_all +decide [ HahnSeries.coeff_truncLT ] ;
  split_ifs at hh <;> simp_all +decide [ HahnSeries.coeff_single ];
  · erw [ HahnSeries.coeff_single ] at hh ; aesop;
  · erw [ HahnSeries.coeff_single ] at hh ; aesop

/-
**Key non-degeneracy.**  When nonzero, the ordered fractional part has a positive
leading coefficient — it is genuinely in `(0,1)` for the `t`-infinitesimal ordering.
-/
theorem ofractG_leadingCoeff_pos (F : ℚ⸨X⸩) (h : ofractG F ≠ 0) :
    0 < (ofractG F).leadingCoeff := by
  by_cases h_coeff : F.coeff 0 = ⌊F.coeff 0⌋;
  · by_cases h_ocorr : ocorr F <;> simp +decide [ h_ocorr, ofractG ] at h ⊢;
    · have h_coeff_zero : (F - ofloorG F).coeff 0 = 1 := by
        unfold ocorr at h_ocorr; norm_num [ ofloorG ] at *;
        split_ifs <;> norm_num [ ocorr ] at *;
        · erw [ HahnSeries.coeff_single ] ; norm_num;
          linarith;
        · linarith [ ‹F.coeff 0 = ⌊F.coeff 0⌋ → 0 ≤ leadingCoeff ( F - ( truncLT 1 ) F ) › h_ocorr.1 ];
      rw [ HahnSeries.leadingCoeff ];
      rw [ show orderTop ( F - ofloorG F ) = 0 from _ ];
      · convert h_coeff_zero.symm ▸ zero_lt_one using 1;
      · refine' le_antisymm _ _;
        · exact HahnSeries.orderTop_le_of_coeff_ne_zero ( by simp +decide [ h_coeff_zero ] );
        · convert ofractG_order_nonneg F using 1;
          rw [ show ofractG F = F - ofloorG F from rfl ];
          grind +suggestions;
    · -- Since $ocorr F$ is false, we have $F - ofloorG F = F - truncLT 1 F$.
      have h_eq : F - ofloorG F = F - HahnSeries.truncLT 1 F := by
        unfold ofloorG at *; simp +decide [ h_ocorr, h_coeff.symm ] at *;
        ext i; by_cases hi : i = 0 <;> simp +decide [ hi, HahnSeries.coeff_truncLT ] ;
        · exact if_pos rfl;
        · split_ifs <;> simp_all +decide [ HahnSeries.coeff_single ];
          · erw [ HahnSeries.coeff_single ] ; aesop;
          · linarith;
          · interval_cases i ; contradiction;
          · erw [ HahnSeries.coeff_single ] ; aesop;
      simp +decide [ h_eq, ocorr ] at *;
      exact lt_of_le_of_ne ( h_ocorr h_coeff ) ( Ne.symm <| by intro H; simp_all +singlePass [ HahnSeries.leadingCoeff_eq_zero ] );
  · rw [ HahnSeries.leadingCoeff ];
    have h_coeff_pos : (ofractG F).coeff 0 = F.coeff 0 - ⌊F.coeff 0⌋ := by
      unfold ofractG ofloorG; simp +decide [ h_coeff ] ;
      split_ifs <;> simp_all +decide [ ocorr ];
      erw [ HahnSeries.coeff_single ] ; aesop;
    rw [ show orderTop ( ofractG F ) = 0 from ?_ ];
    · simp +zetaDelta at *;
      exact_mod_cast h_coeff_pos.symm ▸ Int.fract_pos.mpr h_coeff;
    · refine' le_antisymm _ _;
      · refine' le_trans ( HahnSeries.orderTop_le_of_coeff_ne_zero _ ) _ <;> norm_num [ h_coeff_pos, h ];
        exacts [ 0, by simpa [ h_coeff_pos ] using sub_ne_zero_of_ne h_coeff, by norm_num ];
      · convert ofractG_order_nonneg F using 1;
        simp +decide [ orderTop ];
        rw [ order ] ; aesop

/-
The ordered floor is a rational function (a Laurent polynomial plus a constant).
-/
theorem isRat_ofloorG (F : ℚ⸨X⸩) : IsRat (ofloorG F) := by
  cases' ofloorG_eq_afloorG_or F with h h;
  · exact h.symm ▸ isRat_afloorG F;
  · have h_isRat : IsRat (afloorG F) ∧ IsRat (HahnSeries.C (1 : ℚ)) := by
      exact ⟨ isRat_afloorG F, isRat_one ⟩;
    obtain ⟨ r₁, hr₁ ⟩ := h_isRat.1
    obtain ⟨ r₂, hr₂ ⟩ := h_isRat.2;
    exact ⟨ r₁ - r₂, by aesop ⟩

/-
If `G(F)` is rational then so is `F`.
-/
theorem isRat_of_ogaussG {F : ℚ⸨X⸩} (h : IsRat (ogaussG F)) : IsRat F := by
  rw [ ← ofloorG_add_ofractG F, ofractG_eq_inv_ogaussG F ];
  exact IsRat.add ( isRat_ofloorG F ) ( IsRat.inv h )

/-
`1 - {F}` is supported on nonnegative exponents.
-/
theorem oneSub_ofractG_order_nonneg (F : ℚ⸨X⸩) : 0 ≤ ((1 : ℚ⸨X⸩) - ofractG F).order := by
  -- By definition of `ofractG`, we know that `ofractG F` has nonnegative order.
  have h_order_nonneg : 0 ≤ (ofractG F).order := ofractG_order_nonneg F
  have h_order_neg : ∀ i : ℤ, i < 0 → (1 - ofractG F).coeff i = 0 := by
    intro i hi; rw [ HahnSeries.coeff_sub ] ; simp +decide [ hi, HahnSeries.coeff_one ] ;
    rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
    linarith;
  grind +suggestions

/-
**Upper non-degeneracy.**  `1 - {F}` has a positive leading coefficient: `{F} < 1` in
the `t`-infinitesimal ordering.  Together with `ofractG_leadingCoeff_pos` this is the
two-sided non-degeneracy `0 < {F} < 1` of the paper's Theorem 3.6(i), holding automatically
for the ordered floor.
-/
theorem oneSub_ofractG_leadingCoeff_pos (F : ℚ⸨X⸩) :
    0 < ((1 : ℚ⸨X⸩) - ofractG F).leadingCoeff := by
  unfold ofractG;
  by_cases h : ocorr F <;> simp_all +decide [ ofloorG ];
  · -- In this case, we have `F.coeff 0 = ⌊F.coeff 0⌋`, so `F - (truncLT 0) F - C (⌊F.coeff 0⌋ - 1) = C 1 + (F - truncLT 1 F)`.
    have h_case2 : 1 - (F - ((truncLT 0) F + HahnSeries.C (⌊F.coeff 0⌋ - 1 : ℚ))) = -(F - (truncLT 1) F) := by
      ext i; by_cases hi : i = 0 <;> simp_all +decide [ HahnSeries.coeff_truncLT ] ;
      · erw [ HahnSeries.coeff_single ] ; norm_num;
        linarith [ h.1, Int.floor_le ( F.coeff 0 ), Int.lt_floor_add_one ( F.coeff 0 ) ];
      · split_ifs <;> simp_all +decide [ HahnSeries.coeff_single ];
        · erw [ HahnSeries.coeff_single ] ; aesop;
        · linarith;
        · interval_cases i ; contradiction;
        · erw [ HahnSeries.coeff_single ] ; aesop;
    convert neg_pos.mpr ( show ( F - ( truncLT 1 ) F |> HahnSeries.leadingCoeff ) < 0 from ?_ ) using 1;
    · convert congr_arg HahnSeries.leadingCoeff h_case2 using 1;
      rw [ HahnSeries.leadingCoeff_neg ];
    · exact h.2;
  · -- Since $ocorr F$ is false, we have $F.coeff 0 \neq ⌊F.coeff 0⌋$, so $1 - (F.coeff 0 - ⌊F.coeff 0⌋)$ is positive.
    have h_leading_coeff_pos : 0 < (1 - (F.coeff 0 - ⌊F.coeff 0⌋) : ℚ) := by
      linarith [ Int.floor_le ( F.coeff 0 ), Int.lt_floor_add_one ( F.coeff 0 ) ];
    rw [ HahnSeries.leadingCoeff ];
    rw [ show orderTop ( 1 - ( F - ( ( truncLT 0 ) F + ↑⌊F.coeff 0⌋ ) ) ) = 0 from ?_ ];
    · simp +decide [ WithTop.recTopCoe, HahnSeries.coeff_one, HahnSeries.coeff_truncLT ];
      erw [ HahnSeries.coeff_single ] ; aesop;
    · refine' le_antisymm _ _;
      · refine' le_trans ( HahnSeries.orderTop_le_of_coeff_ne_zero _ ) _ <;> norm_num [ h_leading_coeff_pos.ne' ];
        exact 0;
        · convert h_leading_coeff_pos.ne' using 1;
          erw [ HahnSeries.coeff_single ] ; norm_num;
        · norm_num;
      · convert oneSub_ofractG_order_nonneg F using 1;
        rw [ show ofractG F = F - ( ( truncLT 0 ) F + ↑⌊F.coeff 0⌋ ) from ?_ ];
        · rw [ HahnSeries.orderTop ];
          split_ifs <;> simp_all +decide [ HahnSeries.order ];
        · unfold ofractG ofloorG; aesop;

/-- The complement `1 - {F}` of the ordered fractional part is nonzero: since `{F}` lies in
`[0,1)` for the `t`-infinitesimal ordering, it is never equal to the constant `1`. -/
theorem oneSub_ofractG_ne_zero (F : ℚ⸨X⸩) : (1 : ℚ⸨X⸩) - ofractG F ≠ 0 := by
  intro h
  have hpos := oneSub_ofractG_leadingCoeff_pos F
  rw [h] at hpos
  simp at hpos

/-
**Poincaré positivity from a positive leading coefficient.**  A Laurent series `H`
supported on nonnegative exponents with a positive leading coefficient has eventually
positive Poincaré value.  (`pval H K n · n^s → H.coeff s > 0`, and `n^s > 0`.)
-/
theorem pval_pos_of_leadingCoeff_pos (H : ℚ⸨X⸩) (hne : H ≠ 0) (hord : 0 ≤ H.order)
    (K : ℤ) (hK : H.order ≤ K) (hlead : 0 < H.leadingCoeff) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < pval H K n := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, H.order = s := by
    exact Int.eq_ofNat_of_zero_le hord;
  have h_lim : Filter.Tendsto (fun n : ℕ => pval H K n * (n : ℝ) ^ s) Filter.atTop (nhds ((H.coeff (s : ℤ) : ℝ))) := by
    exact pval_mul_pow_tendsto H s K hs ( by linarith );
  have h_pos : 0 < (H.coeff (s : ℤ) : ℝ) := by
    convert Rat.cast_pos.mpr hlead using 1;
    · rw [ H.leadingCoeff_eq, hs ];
    · infer_instance;
  filter_upwards [ h_lim.eventually ( lt_mem_nhds h_pos ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by nlinarith [ pow_pos ( by positivity : 0 < ( n : ℝ ) ) s ] ;

theorem isRat_of_ogaussG_iterate : ∀ (j : ℕ) {f : ℚ⸨X⸩},
    IsRat (ogaussG^[j] f) → IsRat f := by
  intro j f
  induction' j with j ih generalizing f
  · simp only [Function.iterate_zero, id]; exact id
  · intro h
    rw [Function.iterate_succ_apply'] at h
    exact ih (isRat_of_ogaussG h)

end QPCF