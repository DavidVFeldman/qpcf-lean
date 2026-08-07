import Mathlib

open scoped BigOperators
open Polynomial

/-!
# Quasi-polynomials and the floor of a rational polynomial

This file formalizes:

* `IsQuasiPoly` (Definition 2.1): a function `f : ℕ → ℤ` is a *quasi-polynomial* if
  there is a period `D > 0` and a family of rational polynomials indexed by residues
  `mod D` such that `f n = g (n mod D)` evaluated at `n`.
* `fract_poly_periodic`: for `P ∈ ℚ[x]`, the fractional part `n ↦ {P(n)}` is periodic;
  its period divides the lcm `D` of the denominators of the coefficients of `P`.
* `floor_isQuasiPoly` (Lemma 2.2): for any `P ∈ ℚ[x]`, the function `n ↦ ⌊P(n)⌋`
  is a quasi-polynomial.
-/

namespace QPCF

/-- **Definition 2.1.**  A function `f : ℕ → ℤ` is a *quasi-polynomial* of period `D`
if there is a family `g : ZMod D → ℚ[x]` of rational polynomials such that
`f n = (g (n mod D))(n)` for every `n`. -/
def IsQuasiPoly (f : ℕ → ℤ) : Prop :=
  ∃ (D : ℕ), 0 < D ∧ ∃ (g : ZMod D → Polynomial ℚ),
    ∀ n : ℕ, (f n : ℚ) = (g (n : ZMod D)).eval (n : ℚ)

/-
A period `D` divisible by every coefficient denominator makes `P` change by an
integer under a shift by `D`: `P(n + D) - P(n) ∈ ℤ`.
-/
theorem poly_eval_shift_sub_int (P : Polynomial ℚ) (D : ℕ)
    (hD : ∀ i, ((P.coeff i).den : ℕ) ∣ D) (n : ℤ) :
    ∃ z : ℤ, P.eval (((n : ℤ) + D : ℤ) : ℚ) - P.eval ((n : ℤ) : ℚ) = (z : ℚ) := by
  -- For each $i$, show that $c_i(n+D)^i - c_in^i$ is an integer.
  have h_term_int (i : ℕ) : ∃ z : ℤ, (P.coeff i) * ((n + D : ℚ) ^ i - n ^ i) = z := by
    -- Consider the term $c_i((n+D)^i - n^i)$.
    obtain ⟨c, hc⟩ : ∃ c : ℚ, P.coeff i = c ∧ ∃ k : ℤ, c * D = k := by
      obtain ⟨ k, hk ⟩ := hD i;
      simp +decide [ hk ];
      exact ⟨ ( P.coeff i |> Rat.num ) * k, by push_cast; rw [ ← mul_assoc, ← Rat.mul_den_eq_num ] ⟩;
    obtain ⟨ k, hk ⟩ := hc.2; use k * ( ∑ j ∈ Finset.range i, ( n + D ) ^ j * n ^ ( i - 1 - j ) ) ; simp_all +decide [ ← geom_sum₂_mul ] ; ring;
    rw [ ← hk, mul_comm ];
  choose! z hz using h_term_int; use ∑ i ∈ P.support, z i; simp +decide [ Polynomial.eval_eq_sum, Polynomial.sum_def ] ;
  simp +decide only [← hz, mul_sub, Finset.sum_sub_distrib]

/-
The fractional part of a rational polynomial evaluated at integers is periodic:
there is a period `D > 0` such that `{P(m)} = {P(n)}` whenever `m ≡ n (mod D)`.
-/
theorem fract_poly_periodic (P : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ m n : ℕ, m ≡ n [MOD D] →
      Int.fract (P.eval (m : ℚ)) = Int.fract (P.eval (n : ℚ)) := by
  obtain ⟨ D, hD_pos, hD ⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, ((P.coeff i).den : ℕ) ∣ D := by
    use ∏ i ∈ P.support, (P.coeff i).den;
    exact ⟨ Finset.prod_pos fun i hi => Rat.pos _, fun i => if hi : i ∈ P.support then Finset.dvd_prod_of_mem _ hi else by aesop ⟩;
  -- Then use poly_eval_shift_sub_int: for this D, ∀ n:ℤ, ∃ z, P.eval((n+D:ℤ):ℚ) - P.eval(n:ℚ) = z. This means P(n+D) ≡ P(n) mod 1, so Int.fract(P(n+D)) = Int.fract(P(n)) (since Int.fract is invariant under adding integers: Int.fract (a + z) = Int.fract a).
  have h_shift : ∀ n : ℕ, Int.fract (P.eval ((n + D : ℕ) : ℚ)) = Int.fract (P.eval (n : ℚ)) := by
    intro n
    have h_diff : ∃ z : ℤ, (P.eval ((n + D : ℕ) : ℚ)) - (P.eval ((n : ℕ) : ℚ)) = z := by
      convert poly_eval_shift_sub_int P D hD n using 1;
    rw [ Int.fract_eq_fract ] ; aesop;
  refine' ⟨ D, hD_pos, fun m n hmn => _ ⟩;
  -- By definition of modular equivalence, there exists some integer $k$ such that $m = n + kD$ or $n = m + kD$.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = n + k * D ∨ n = m + k * D := by
    rw [ ← Nat.mod_add_div m D, ← Nat.mod_add_div n D, hmn ];
    cases le_total ( m / D ) ( n / D ) <;> [ exact ⟨ n / D - m / D, Or.inr <| by nlinarith [ Nat.sub_add_cancel ‹_› ] ⟩ ; exact ⟨ m / D - n / D, Or.inl <| by nlinarith [ Nat.sub_add_cancel ‹_› ] ⟩ ];
  rcases hk with ( rfl | rfl ) <;> induction' k with k ih <;> simp_all +decide [ Nat.succ_mul, ← add_assoc ];
  · specialize h_shift ( n + k * D ) ; aesop;
  · exact Eq.symm ( by simpa [ add_assoc ] using h_shift ( m + k * D ) )

/-
**Lemma 2.2 (Floor of a rational polynomial).**  For any `P ∈ ℚ[x]`, the function
`n ↦ ⌊P(n)⌋` is a quasi-polynomial.
-/
theorem floor_isQuasiPoly (P : Polynomial ℚ) :
    IsQuasiPoly (fun n => ⌊P.eval (n : ℚ)⌋) := by
  -- By fract_poly_periodic, there exists a period $D > 0$ such that $\{P(n)\}$ is periodic.
  obtain ⟨D, hD_pos, hD_period⟩ : ∃ D : ℕ, 0 < D ∧ ∀ m n : ℕ, m ≡ n [MOD D] → Int.fract (P.eval (m : ℚ)) = Int.fract (P.eval (n : ℚ)) := fract_poly_periodic P;
  refine' ⟨ D, hD_pos, fun z => P - Polynomial.C ( Int.fract ( P.eval ( z.val : ℚ ) ) ), fun n => _ ⟩ ; ring_nf ;
  simp +decide [ ZMod.val_natCast, hD_period _ _ ( Nat.mod_modEq _ _ ) ]

end QPCF