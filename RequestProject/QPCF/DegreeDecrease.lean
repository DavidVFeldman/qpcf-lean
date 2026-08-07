import Mathlib
import RequestProject.QPCF.Termination

/-!
# Lemma 5.2: the degree-decrease (pole-count decrease) step, fully proved

`RequestProject.QPCF.Termination` states the rational ⇒ termination direction of
Construction 2.5 / Proposition 3.5 modulo a single pole-counting fact `DegreeDecreaseStep`:
taking the fractional part of the inverse of a *proper* rational function strictly lowers
the `RatFunc` height `ratHeightR r = max (deg num) (deg denom)`.

Here we prove that fact unconditionally (`degreeDecreaseStep_holds`) and derive the
unconditional forms of the theorems that were previously threaded through the hypothesis:

* `properTerminates_uncond`, `isRat_terminates_uncond`, `terminates_iff_isRat_uncond`.

## Foundational coercion/order facts

The proof rests on identifying the `t`-adic (`HahnSeries.order`) valuation of the canonical
embedding `Q(t) ↪ Q((t))` with polynomial trailing degrees.
-/

namespace QPCF

open HahnSeries GaussStructure LaurentSeries Polynomial
open scoped LaurentSeries

/-- The coefficients of the Laurent-series coercion of a polynomial. -/
theorem coeff_poly_coe (p : ℚ[X]) (i : ℤ) :
    ((p : ℚ⸨X⸩)).coeff i = if i < 0 then 0 else p.coeff i.natAbs := by
  rw [← RatFunc.coe_coe, PowerSeries.coeff_coe]; simp [Polynomial.coeff_coe]

/-- A nonzero polynomial has nonzero Laurent-series coercion. -/
theorem poly_coe_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : ((p : ℚ⸨X⸩)) ≠ 0 := by
  intro h; apply hp; ext n
  have := coeff_poly_coe p n; rw [h] at this; simp at this
  have h2 : p.coeff (n : ℤ).natAbs = 0 := by
    by_cases hn : (n:ℤ) < 0
    · omega
    · simpa [hn] using this.symm
  simpa using h2

/-- The `t`-adic order of the coercion of a nonzero polynomial is its trailing degree. -/
theorem order_poly_coe (p : ℚ[X]) (hp : p ≠ 0) :
    ((p : ℚ⸨X⸩)).order = (p.natTrailingDegree : ℤ) := by
  have hcne : ((p : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hp
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero (g := (p.natTrailingDegree : ℤ))
    rw [coeff_poly_coe]
    simp only [if_neg (by omega : ¬ ((p.natTrailingDegree:ℤ) < 0)), Int.natAbs_natCast]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  · rw [HahnSeries.le_order_iff_forall hcne]
    intro j hj; rw [coeff_poly_coe]
    split_ifs with h
    · rfl
    · apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree; omega

/-- The order of the inverse of a nonzero Laurent series is the negation of its order. -/
theorem order_laurent_inv (a : ℚ⸨X⸩) (ha : a ≠ 0) : (a⁻¹).order = - a.order := by
  have : (a * a⁻¹).order = a.order + a⁻¹.order := HahnSeries.order_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, HahnSeries.order_one] at this; omega

/-- The `t`-adic order of a rational function equals the difference of the trailing degrees
of its numerator and denominator. -/
theorem order_ratFunc_coe (r : RatFunc ℚ) (hr : (r:ℚ⸨X⸩) ≠ 0) :
    (r : ℚ⸨X⸩).order = (r.num.natTrailingDegree : ℤ) - (r.denom.natTrailingDegree : ℤ) := by
  have hnum : r.num ≠ 0 := by
    intro h; apply hr; rw [← RatFunc.num_div_denom r, h]; simp
  have hden : r.denom ≠ 0 := r.denom_ne_zero
  have hnc : ((r.num : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hnum
  have hdc : ((r.denom : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hden
  have key : (r : ℚ⸨X⸩) = (r.num : ℚ⸨X⸩) * ((r.denom : ℚ⸨X⸩))⁻¹ := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, div_eq_mul_inv]; rfl
  rw [key, HahnSeries.order_mul hnc (inv_ne_zero hdc),
    order_laurent_inv _ hdc, order_poly_coe _ hnum, order_poly_coe _ hden]
  ring

/-- The Laurent-series coercion of `X ^ m` is the monomial `single m 1`. -/
theorem coe_poly_X_pow (m : ℕ) : ((X ^ m : ℚ[X]) : ℚ⸨X⸩) = HahnSeries.single (m:ℤ) (1:ℚ) := by
  ext i
  rw [coeff_poly_coe, HahnSeries.coeff_single, Polynomial.coeff_X_pow]
  by_cases h : i = (m:ℤ)
  · simp [h]
  · rw [if_neg h]
    by_cases hlt : i < 0
    · simp [hlt]
    · rw [if_neg hlt, if_neg (by omega : ¬ (i.natAbs = m))]

/-- The Laurent-series coercion is multiplicative on polynomials. -/
theorem coe_poly_mul (p q : ℚ[X]) : ((p*q:ℚ[X]):ℚ⸨X⸩) = (p:ℚ⸨X⸩)*(q:ℚ⸨X⸩) := by
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, ← RatFunc.coe_coe, Polynomial.coe_mul, map_mul]

/-- A polynomial factors as `X ^ (trailing degree) * A` with `A(0) ≠ 0`. -/
theorem polyFactorTrailing {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ A : ℚ[X], p = X ^ p.natTrailingDegree * A ∧ A.coeff 0 ≠ 0 := by
  have hdvd : X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr (fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd)
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨A, hA, ?_⟩
  intro h0
  obtain ⟨C, hC⟩ := Polynomial.X_dvd_iff.mpr h0
  have hdvd2 : X ^ (p.natTrailingDegree + 1) ∣ p := by
    refine ⟨C, ?_⟩; conv_lhs => rw [hA, hC]
    ring
  rw [Polynomial.X_pow_dvd_iff] at hdvd2
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (hdvd2 _ (by omega))

/-- The height of a quotient of polynomials is bounded by the max of their degrees. -/
theorem ratHeightR_div_le (N A : ℚ[X]) (hA : A ≠ 0) :
    ratHeightR (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) A)
      ≤ max N.natDegree A.natDegree := by
  set r := algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) A with hr
  have hnum : r.num.natDegree ≤ N.natDegree := by
    by_cases hN : N = 0
    · simp [hr, hN]
    · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd N hA) hN
  have hden : r.denom.natDegree ≤ A.natDegree :=
    Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd N A) hA
  unfold ratHeightR
  omega

/-- The Laurent-series coercion respects subtraction of polynomials. -/
theorem coe_poly_sub (p q : ℚ[X]) : ((p - q:ℚ[X]):ℚ⸨X⸩) = (p:ℚ⸨X⸩) - (q:ℚ⸨X⸩) := by
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, ← RatFunc.coe_coe, Polynomial.coe_sub, map_sub]

/-
**Congruence step (polynomial content of the analytic core).**  Since `A(0) ≠ 0`, the
polynomial `A` is a unit modulo `X^(m+1)`, so there is a polynomial `T` of degree `≤ m` with
`T·A ≡ denom (mod X^(m+1))`.
-/
theorem core_T (A denom : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ) :
    ∃ T : ℚ[X], T.natDegree ≤ m ∧ X ^ (m+1) ∣ (denom - T * A) := by
  -- By definition of $A$ and $denom$, we know that $A$ is coprime with $X$ (since $A.coeff 0 \neq 0$).
  have hA_coprime : IsCoprime A (Polynomial.X ^ (m + 1)) := by
    refine' IsCoprime.pow_right _;
    exact IsCoprime.symm ( Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun h => hA0 <| Polynomial.coeff_zero_eq_eval_zero A ▸ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h ( by norm_num ) );
  -- By Bezout's identity, there exist polynomials $U$ and $V$ such that $A*U + X^{m+1}*V = denom$.
  obtain ⟨U, V, h_bezout⟩ : ∃ U V : Polynomial ℚ, A * U + Polynomial.X ^ (m + 1) * V = denom := by
    exact ⟨ hA_coprime.choose * denom, hA_coprime.choose_spec.choose * denom, by linear_combination' hA_coprime.choose_spec.choose_spec * denom ⟩;
  refine' ⟨ U %ₘ ( Polynomial.X ^ ( m + 1 ) ), _, _ ⟩;
  · have := Polynomial.natDegree_modByMonic_lt U ( Polynomial.monic_X_pow ( m + 1 ) );
    exact Nat.le_of_lt_succ ( lt_of_lt_of_le ( this ( by exact ne_of_apply_ne Polynomial.natDegree ( by norm_num ) ) ) ( by norm_num ) );
  · rw [ ← h_bezout, Polynomial.modByMonic_eq_sub_mul_div _ ( Polynomial.monic_X_pow _ ) ];
    exact ⟨ V + ( U /ₘ X ^ ( m + 1 ) ) * A, by ring ⟩

/-
**Floor identity (analytic content of the core).**  With `T` as in `core_T`, the floor
of `w = single (-m) 1 * ↑denom * (↑A)⁻¹` is exactly `single (-m) 1 * ↑T`.
-/
theorem core_floor (A denom T : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ)
    (hTdeg : T.natDegree ≤ m) (hTdvd : X ^ (m+1) ∣ (denom - T * A)) :
    (fieldLaurentGauss ℚ).floor
        (HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹)
      = HahnSeries.single (-(m:ℤ)) (1:ℚ) * (T : ℚ⸨X⸩) := by
  by_contra h_floor_neq;
  obtain ⟨C, hC⟩ : ∃ C : ℚ[X], denom - T * A = Polynomial.X ^ (m + 1) * C := hTdvd
  set w : ℚ⸨X⸩ := (HahnSeries.single (-m : ℤ) 1) * (denom : ℚ⸨X⸩) * (A : ℚ⸨X⸩)⁻¹
  set L : ℚ⸨X⸩ := (HahnSeries.single (-m : ℤ) 1) * (T : ℚ⸨X⸩)
  have hw : w - L = (HahnSeries.single (1 : ℤ) 1) * (C : ℚ⸨X⸩) * (A : ℚ⸨X⸩)⁻¹ := by
    have hw : w - L = (HahnSeries.single (-m : ℤ) 1) * ((denom : ℚ⸨X⸩) - (T : ℚ⸨X⸩) * (A : ℚ⸨X⸩)) * (A : ℚ⸨X⸩)⁻¹ := by
      simp +zetaDelta at *;
      simp +decide [ mul_sub, sub_mul, mul_assoc, mul_left_comm ];
      rw [ mul_left_comm, mul_inv_cancel₀, mul_one ];
      exact poly_coe_ne_zero ( by aesop );
    have hw : (denom : ℚ⸨X⸩) - (T : ℚ⸨X⸩) * (A : ℚ⸨X⸩) = (HahnSeries.single (m + 1 : ℤ) 1) * (C : ℚ⸨X⸩) := by
      convert congr_arg ( fun p : Polynomial ℚ => ( p : ℚ⸨X⸩ ) ) hC using 1;
      · simp only [ coe_poly_sub, coe_poly_mul ];
      · simp +decide [ coe_poly_mul, coe_poly_X_pow ];
    simp_all +decide [ mul_assoc ];
    rw [ ← mul_assoc, HahnSeries.single_mul_single ] ; norm_num;
  have h_floor_w : (fieldLaurentGauss ℚ).floor w = L := by
    have h_floor_L : (fieldLaurentGauss ℚ).floor L = L := by
      apply fieldLaurentFloor_eq_self;
      intro i hi; simp +decide [ L, HahnSeries.coeff_mul ] ;
      refine' Finset.sum_eq_zero fun x hx => _;
      by_cases h : x.1 = -m <;> simp_all +decide;
      rw [ coeff_poly_coe ] at hx ; simp_all +decide;
      exact hx.1.2 ( Polynomial.coeff_eq_zero_of_natDegree_lt <| by linarith [ abs_of_nonneg hx.1.1 ] )
    have h_floor_w_minus_L : (fieldLaurentGauss ℚ).floor (w - L) = 0 := by
      apply floor_eq_zero_of_order_ge_one;
      by_cases hC0 : C = 0 <;> by_cases hA0 : A = 0 <;> simp_all +decide;
      · simp_all +decide [ sub_eq_iff_eq_add ];
        exfalso; apply h_floor_neq
        rw [ show ((0:ℚ[X]) : RatFunc ℚ) = 0 from map_zero _, map_zero, mul_zero, zero_mul, zero_add ]
        exact h_floor_L
      · rw [ order_mul_eq, order_mul_eq ] <;> norm_num [ order_poly_coe, hC0, hA0 ];
        · rw [ order_laurent_inv ] ; norm_num [ order_poly_coe, hA0 ];
          · rw [ Polynomial.natTrailingDegree_eq_zero.mpr ] <;> aesop;
          · exact poly_coe_ne_zero hA0;
        · grind;
        · grind;
        · grind
    convert congr_arg₂ ( · + · ) h_floor_L h_floor_w_minus_L using 1;
    · convert HahnSeries.truncLT_add _ _ _ using 1;
      rw [ add_sub_cancel ];
      rfl;
    · ring;
  contradiction

/-- **Analytic core of Lemma 5.2.**  For `A(0) ≠ 0`, `denom ≠ 0`, and any `m`, the
fractional part of `w = t⁻ᵐ · denom · A⁻¹` (which is `(t⁻¹)`-adic) is again `N' · A⁻¹` for
a polynomial `N'` whose degree, shifted by `m`, is bounded by `max (deg denom) (m + deg A)`. -/
theorem fract_inv_core (A denom : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ) :
    ∃ N' : ℚ[X],
      (fieldLaurentGauss ℚ).fract
          (HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹)
          = (N' : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹
        ∧ N'.natDegree + m ≤ max denom.natDegree (m + A.natDegree) := by
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0
  have hAc : ((A : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hAne
  obtain ⟨T, hTdeg, hTdvd⟩ := core_T A denom hA0 m
  obtain ⟨N', hN'⟩ : X ^ m ∣ (denom - T * A) := dvd_trans (pow_dvd_pow X (by omega)) hTdvd
  refine ⟨N', ?_, ?_⟩
  · have hfloor := core_floor A denom T hA0 m hTdeg hTdvd
    rw [GaussStructure.fract, hfloor]
    have hset : HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹
        - HahnSeries.single (-(m:ℤ)) (1:ℚ) * (T : ℚ⸨X⸩)
        = HahnSeries.single (-(m:ℤ)) (1:ℚ) * ((denom - T*A : ℚ[X]) : ℚ⸨X⸩) * ((A:ℚ⸨X⸩))⁻¹ := by
      rw [coe_poly_sub, coe_poly_mul]
      field_simp
    rw [hset, hN', coe_poly_mul, coe_poly_X_pow]
    rw [show HahnSeries.single (-(m:ℤ)) (1:ℚ)
            * (HahnSeries.single (m:ℤ) (1:ℚ) * (N':ℚ⸨X⸩)) * ((A:ℚ⸨X⸩))⁻¹
          = (HahnSeries.single (-(m:ℤ)) (1:ℚ) * HahnSeries.single (m:ℤ) (1:ℚ))
              * ((N':ℚ⸨X⸩) * ((A:ℚ⸨X⸩))⁻¹) from by ring]
    rw [HahnSeries.single_mul_single]
    simp
  · by_cases hDzero : denom - T * A = 0
    · have hN'0 : N' = 0 := by
        rw [hDzero] at hN'
        exact (mul_eq_zero.mp hN'.symm).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
      subst hN'0; simp
    · have hN'ne : N' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hN'; exact hDzero hN'
      have hdegD : (denom - T*A).natDegree = m + N'.natDegree := by
        rw [hN', Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hN'ne,
          Polynomial.natDegree_X_pow]
      have hle1 : (denom - T*A).natDegree ≤ max denom.natDegree (T*A).natDegree :=
        Polynomial.natDegree_sub_le _ _
      have hle2 : (T*A).natDegree ≤ T.natDegree + A.natDegree := Polynomial.natDegree_mul_le
      omega

/-- **Lemma 5.2 (pole-count decrease), fully proved.** -/
theorem degreeDecreaseStep_holds : DegreeDecreaseStep := by
  intro r hord hr0
  -- Numerator factorisation `r.num = X^m * A`.
  have hnum : r.num ≠ 0 := by
    intro h; apply hr0; rw [← RatFunc.num_div_denom r, h]; simp
  have hden : r.denom ≠ 0 := r.denom_ne_zero
  set m := r.num.natTrailingDegree with hm
  obtain ⟨A, hAeq, hA0⟩ := polyFactorTrailing hnum
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0
  -- `m ≥ 1` from `order r ≥ 1`.
  have hord' : (r : ℚ⸨X⸩).order = (m : ℤ) - (r.denom.natTrailingDegree : ℤ) :=
    order_ratFunc_coe r hr0
  have hm1 : 1 ≤ m := by
    have : (1:ℤ) ≤ (m:ℤ) - (r.denom.natTrailingDegree : ℤ) := by rw [← hord']; exact hord
    omega
  -- degree of numerator.
  have hdegnum : r.num.natDegree = m + A.natDegree := by
    rw [hAeq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hAne,
      Polynomial.natDegree_X_pow]
  -- Express `(↑r)⁻¹`.
  have hnc : ((r.num : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hnum
  have hdc : ((r.denom : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hden
  have hAc : ((A : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hAne
  have hnum_coe : (r.num : ℚ⸨X⸩) = HahnSeries.single (m:ℤ) (1:ℚ) * (A : ℚ⸨X⸩) := by
    rw [hAeq, coe_poly_mul, coe_poly_X_pow]
  have hrinv : (r : ℚ⸨X⸩)⁻¹
      = HahnSeries.single (-(m:ℤ)) (1:ℚ) * (r.denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹ := by
    have hkey : (r : ℚ⸨X⸩) = (r.num : ℚ⸨X⸩) * ((r.denom : ℚ⸨X⸩))⁻¹ := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀, div_eq_mul_inv]; rfl
    rw [hkey, mul_inv, inv_inv, hnum_coe, mul_inv]
    rw [show (HahnSeries.single (m:ℤ) (1:ℚ))⁻¹ = HahnSeries.single (-(m:ℤ)) (1:ℚ) from by
      rw [HahnSeries.inv_single]; simp]
    ring
  -- Apply the analytic core.
  obtain ⟨N', hN'eq, hN'deg⟩ := fract_inv_core A r.denom hA0 m
  refine ⟨algebraMap ℚ[X] (RatFunc ℚ) N' / algebraMap ℚ[X] (RatFunc ℚ) A, ?_, ?_⟩
  · rw [hrinv, hN'eq, map_div₀, div_eq_mul_inv]; rfl
  · -- Height bound.
    have hle := ratHeightR_div_le N' A hAne
    have hheight : ratHeightR r = max r.num.natDegree r.denom.natDegree := rfl
    -- `ratHeightR r = max (m + deg A) (deg denom)`.
    have hge : m ≤ ratHeightR r := by
      rw [hheight, hdegnum]; omega
    omega

/-- Unconditional form of `properTerminates`. -/
theorem properTerminates_uncond (n : ℕ) (r : RatFunc ℚ) (hord : 1 ≤ (r : ℚ⸨X⸩).order)
    (hle : ratHeightR r ≤ n) : Terminates (r : ℚ⸨X⸩) :=
  properTerminates degreeDecreaseStep_holds n r hord hle

/-- **Proposition 3.5 (rational ⇒ termination), unconditional.** -/
theorem isRat_terminates_uncond {f : ℚ⸨X⸩} (hr : IsRat f) : Terminates f :=
  isRat_terminates degreeDecreaseStep_holds hr

/-- **The termination characterization of Construction 2.5, unconditional.** -/
theorem terminates_iff_isRat_uncond {f : ℚ⸨X⸩} : Terminates f ↔ IsRat f :=
  terminates_iff_isRat degreeDecreaseStep_holds

end QPCF