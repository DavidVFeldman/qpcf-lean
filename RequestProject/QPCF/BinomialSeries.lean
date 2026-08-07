import Mathlib
import RequestProject.QPCF.LaurentRational

/-!
# The binomial series `(1+t)^α` and its irrationality (Section 7 concrete input)

The application of Section 7 (`RequestProject.QPCF.Section7`, `theorem_7_1`) is stated for a
*general* irrational governing series `L`.  For the paper's concrete family
`aₙ = ((n+1)/n)^α` with `α ∈ ℚ ∖ ℤ`, the governing series is the **binomial series**
`L = (1+t)^α ∈ ℚ((t))`, whose `k`-th coefficient is the generalized binomial coefficient
`Ring.choose α k`.

This file constructs that series and discharges the **irrationality input** `hL : ¬ IsRat L`
of `theorem_7_1`:

* `oneAddPow α : ℚ((t))` — the binomial series `∑_{k≥0} (α choose k) tᵏ`.
* `oneAddPow_mul` — the functional equation `(1+t)^α · (1+t)^β = (1+t)^{α+β}`, i.e. the
  Chu–Vandermonde identity `Ring.add_choose_eq` transported through the Cauchy product.
* `oneAddPow_not_isRat` — for `α ∈ ℚ ∖ ℤ`, `(1+t)^α` is **not** a rational function of `t`.

The irrationality argument is purely algebraic (avoiding the transcendence claim of the
paper's proof, which is stronger than needed): writing `α = p/q` in lowest terms with
`q ≥ 2`, if `(1+t)^α = r` were rational then `r^q = (1+t)^p`, so in `RatFunc ℚ` the element
`(X+1)^p` would be a `q`-th power; comparing the multiplicity of the irreducible `X+1`
(`Polynomial.rootMultiplicity (-1)`) forces `q ∣ p`, contradicting `gcd(p,q)=1`, `q ≥ 2`.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Polynomial PowerSeries HahnSeries
open scoped LaurentSeries

/-- The binomial power series `∑_{k≥0} (α choose k) Xᵏ ∈ ℚ⟦X⟧`. -/
noncomputable def oneAddPowPS (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => Ring.choose α k)

/-- **The binomial series `(1+t)^α ∈ ℚ((t))`**, coefficients the generalized binomial
coefficients `Ring.choose α k`. -/
noncomputable def oneAddPow (α : ℚ) : ℚ⸨X⸩ := (oneAddPowPS α : ℚ⸨X⸩)

@[simp] theorem oneAddPowPS_coeff (α : ℚ) (k : ℕ) :
    PowerSeries.coeff k (oneAddPowPS α) = Ring.choose α k := by
  simp [oneAddPowPS]

/-
**Chu–Vandermonde as a functional equation (power-series form).**
-/
theorem oneAddPowPS_mul (α β : ℚ) :
    oneAddPowPS α * oneAddPowPS β = oneAddPowPS (α + β) := by
  ext k;
  rw [ PowerSeries.coeff_mul, oneAddPowPS ];
  convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) using 1;
  · convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) |> Eq.symm using 1;
    exact Finset.sum_congr rfl fun _ _ => by rw [ PowerSeries.coeff_mk, oneAddPowPS_coeff ] ;
  · convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) using 1;
    convert oneAddPowPS_coeff ( α + β ) k using 1

/-- **The functional equation `(1+t)^α · (1+t)^β = (1+t)^{α+β}`.** -/
theorem oneAddPow_mul (α β : ℚ) : oneAddPow α * oneAddPow β = oneAddPow (α + β) := by
  rw [oneAddPow, oneAddPow, oneAddPow, ← PowerSeries.coe_mul, oneAddPowPS_mul]

theorem oneAddPowPS_zero : oneAddPowPS 0 = 1 := by
  -- By definition of `Ring.choose`, we know that `Ring.choose 0 k = 1` if `k = 0` and `0` otherwise.
  have h_choose : ∀ k : ℕ, Ring.choose (0 : ℚ) k = if k = 0 then 1 else 0 := by
    grind +suggestions;
  -- By definition of power series, if the coefficients are equal for all k, then the power series are equal.
  ext k
  simp [h_choose]

@[simp] theorem oneAddPow_zero : oneAddPow 0 = 1 := by
  rw [oneAddPow, oneAddPowPS_zero]; exact map_one _

/-- Powers: `((1+t)^α)^n = (1+t)^{n·α}`. -/
theorem oneAddPow_pow (α : ℚ) (n : ℕ) : (oneAddPow α) ^ n = oneAddPow ((n : ℚ) * α) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, oneAddPow_mul]; congr 1; push_cast; ring

/-
`(1+t)^1 = 1 + t`, matching the image of `X + 1 ∈ ℚ(t)`.
-/
theorem oneAddPow_one_eq : oneAddPow 1 = ((RatFunc.X + 1 : RatFunc ℚ) : ℚ⸨X⸩) := by
  -- By definition of `oneAddPow`, we have `oneAddPow 1 = 1 + PowerSeries.X`.
  have h_oneAddPow_one : oneAddPowPS 1 = 1 + PowerSeries.X := by
    ext k;
    rcases k with ( _ | _ | k ) <;> simp +decide [ oneAddPowPS, PowerSeries.coeff_one, PowerSeries.coeff_X ];
    grind +suggestions;
  convert congr_arg ( fun x : PowerSeries ℚ => ( x : ℚ⸨X⸩ ) ) h_oneAddPow_one using 1 ; ring;
  norm_num [ Algebra.smul_def ]

/-
The image of `(X+1)^m ∈ ℚ(t)` in `ℚ((t))` is the binomial series `(1+t)^m`.
-/
theorem coe_ratX_add_one_zpow (m : ℤ) :
    (((RatFunc.X + 1 : RatFunc ℚ) ^ m : RatFunc ℚ) : ℚ⸨X⸩) = oneAddPow (m : ℚ) := by
  induction m using Int.induction_on <;> simp_all +decide;
  · simp_all +decide [ ← oneAddPow_mul ];
    simp_all +decide [ oneAddPow_one_eq ];
    norm_cast ; simp_all +decide [ pow_succ ];
  · simp_all +decide [ zpow_sub₀, show ( single 1 1 + 1 : ℚ⸨X⸩ ) ≠ 0 from by exact ne_of_apply_ne ( fun x => x.coeff 0 ) ( by norm_num ) ];
    have h_inv : oneAddPow (-1 : ℚ) * ((single 1 1 : ℚ⸨X⸩) + 1) = 1 := by
      convert oneAddPow_mul ( -1 ) 1 using 1 ; norm_num [ oneAddPow_one_eq ];
      norm_num [ oneAddPow_zero ];
    rw [ div_eq_mul_inv, inv_eq_of_mul_eq_one_left h_inv ];
    convert oneAddPow_mul _ _ using 1 ; ring

/-
**Multiplicity obstruction.**  If `r ∈ ℚ(t)` satisfies `r^q = (X+1)^p`,
then `q ∣ p`.  Proved by comparing the `(X+1)`-adic multiplicity of both sides.
-/
theorem qpow_ratX_dvd {r : RatFunc ℚ} {q : ℕ} {p : ℤ}
    (h : r ^ q = (RatFunc.X + 1 : RatFunc ℚ) ^ p) : (q : ℤ) ∣ p := by
  -- Let A = r.num, B = r.denom and e = (p + n).toNat for n = p.natAbs.
  obtain ⟨A, B, hA, hB, h_eq⟩ : ∃ A B : Polynomial ℚ, r.num = A ∧ r.denom = B ∧ B ≠ 0 ∧ A^q * (Polynomial.X + 1)^p.natAbs = (Polynomial.X + 1)^((p + p.natAbs).toNat) * B^q := by
    have h_eq : (r.num / r.denom : RatFunc ℚ) ^ q * (RatFunc.X + 1 : RatFunc ℚ) ^ p.natAbs = (RatFunc.X + 1 : RatFunc ℚ) ^ ((p + p.natAbs).toNat) := by
      convert congr_arg ( · * ( RatFunc.X + 1 ) ^ p.natAbs ) h using 1;
      · have h_eq : r = (r.num / r.denom : RatFunc ℚ) := (RatFunc.num_div_denom r).symm
        rw [ ← h_eq ];
      · cases p <;> simp +decide [ -zpow_natCast, -zpow_add' ];
        · norm_cast ; ring;
        · simp +decide [ Int.negSucc_eq, add_assoc ];
          rw [ inv_mul_cancel₀ ];
          -- Since $X + 1$ is a non-zero polynomial, its power is also non-zero.
          have h_nonzero : (Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
            exact Polynomial.X_add_C_ne_zero _;
          have h_nonzero : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1)) ≠ 0 := by
            grind +suggestions;
          exact pow_ne_zero _ ( by simpa using h_nonzero );
    have h_eq_poly : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.num ^ q * (Polynomial.X + 1) ^ p.natAbs)) = (algebraMap (Polynomial ℚ) (RatFunc ℚ) ((Polynomial.X + 1) ^ ((p + p.natAbs).toNat) * r.denom ^ q)) := by
      convert congr_arg ( fun x : RatFunc ℚ => x * ( algebraMap ℚ[X] ( RatFunc ℚ ) r.denom ) ^ q ) h_eq using 1 <;> norm_num ; ring;
      simp +decide [ mul_assoc, mul_comm ];
      exact Or.inl ( by rw [ inv_mul_eq_div, eq_div_iff ( pow_ne_zero _ <| by exact RatFunc.algebraMap_ne_zero <| by exact RatFunc.denom_ne_zero _ ) ] ; ring! );
    exact ⟨ _, _, rfl, rfl, RatFunc.denom_ne_zero _, by exact ( IsFractionRing.injective ( Polynomial ℚ ) ( RatFunc ℚ ) ) h_eq_poly ⟩;
  -- Apply Polynomial.rootMultiplicity (-1) to both sides.
  have h_rootMultiplicity : Polynomial.rootMultiplicity (-1 : ℚ) (A^q * (Polynomial.X + 1)^p.natAbs) = Polynomial.rootMultiplicity (-1 : ℚ) ((Polynomial.X + 1)^((p + p.natAbs).toNat) * B^q) := by
    rw [h_eq.right];
  rw [ Polynomial.rootMultiplicity_mul, Polynomial.rootMultiplicity_mul ] at h_rootMultiplicity;
  · -- By definition of root multiplicity, we know that rootMultiplicity (-1) (A^q) = q * rootMultiplicity (-1) A and similarly for B.
    have h_rootMultiplicity_powers : ∀ (P : Polynomial ℚ) (k : ℕ), rootMultiplicity (-1 : ℚ) (P^k) = k * rootMultiplicity (-1 : ℚ) P := by
      intro P k; induction k <;> simp_all +decide [ pow_succ, Nat.succ_mul ] ;
      by_cases hP : P = 0 <;> simp_all +decide [ rootMultiplicity_mul ];
    simp_all +decide [ add_comm ];
    rw [ show ( 1 + Polynomial.X : Polynomial ℚ ) = ( Polynomial.X - Polynomial.C ( -1 ) ) by simpa using by ring, Polynomial.rootMultiplicity_X_sub_C ] at h_rootMultiplicity ; norm_num at h_rootMultiplicity;
    cases abs_cases p <;> simp_all +decide;
    · exact ⟨ rootMultiplicity ( -1 ) A - rootMultiplicity ( -1 ) B, by nlinarith [ abs_of_nonneg ‹_›, Int.toNat_of_nonneg ( by linarith : 0 ≤ p + p ) ] ⟩;
    · exact ⟨ - ( rootMultiplicity ( -1 ) B - rootMultiplicity ( -1 ) A ), by nlinarith [ abs_of_nonpos ( by linarith : p ≤ 0 ) ] ⟩;
  · exact mul_ne_zero ( pow_ne_zero _ ( Polynomial.X_add_C_ne_zero _ ) ) ( pow_ne_zero _ h_eq.1 );
  · simp_all +decide;
    exact fun h => absurd h <| Polynomial.X_add_C_ne_zero _

/-
**Irrationality of `(1+t)^α` for `α ∉ ℤ`.**  This discharges the `hL : ¬ IsRat L`
hypothesis of `theorem_7_1` for `L = (1+t)^α`.
-/
theorem oneAddPow_not_isRat {α : ℚ} (hα : α.den ≠ 1) : ¬ IsRat (oneAddPow α) := by
  intro hL
  obtain ⟨r, hr⟩ := hL
  set q := α.den
  set p := α.num
  have hp : (q : ℤ) * α = p := by
    simp +zetaDelta at *
  have h_pow : (r : ℚ⸨X⸩) ^ q = oneAddPow p := by
    simp_all +decide [ ← hp, oneAddPow_pow ]
  have h_eq : r ^ q = (RatFunc.X + 1 : RatFunc ℚ) ^ p := by
    convert h_pow using 1;
    rw [ ← coe_ratX_add_one_zpow ] ; norm_cast;
  have h_div : (q : ℤ) ∣ p := by
    exact qpow_ratX_dvd h_eq
  have h_contra : q ∣ Int.natAbs p := by
    exact Int.natCast_dvd.mp h_div
  have h_gcd : Nat.gcd (Int.natAbs p) q = 1 := by
    exact α.reduced
  have h_final : q = 1 := by
    exact Nat.dvd_one.mp ( h_gcd ▸ Nat.dvd_gcd h_contra ( dvd_refl q ) )
  contradiction

end QPCF