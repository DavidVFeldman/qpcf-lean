import Beta.Base
import Forward.Part2
import Forward.Part3

/-!
# β₁: governance and resolution over free ultrafilters

All resolution clauses carry a member of the ultrafilter inside each order or depth
quantifier.  The `Nonempty Remainder` instance from `Beta.Base` is therefore in scope.
-/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false

/-- Poincaré governance at one free ultrafilter.  The witnessing large set may depend
on the requested order. -/
def GovAtU (U : Remainder) (g : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, ∃ C : ℝ,
    {n : ℕ | 1 ≤ n ∧ |a n - QPCF.pval g N n| ≤ C * (n : ℝ) ^ (-(N + 1))} ∈ U.1

/-- Governance by a continuous Laurent-series family on the remainder. -/
def GovBeta (F : C(Remainder, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ U : Remainder, GovAtU U (F U) a

/-- The β-governed sequence space. -/
def SGovBeta : Set (ℕ → ℝ) :=
  {a | ∃ F : C(Remainder, ℚ⸨X⸩), GovBeta F a}

/-- Arm A through depth `m`, with its witness set selected by `U`. -/
def ArmAU (a : ℕ → ℝ) (U : Remainder) (m : ℕ) : Prop :=
  ∃ (S : Set ℕ), S ∈ U.1 ∧ ∃ p : Fin (m + 1) → Polynomial ℚ,
    (∀ j, ∀ᶠ n in atTop, n ∈ S →
      QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
    (∀ j, ∀ n ∈ S, 1 ≤ n → ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j, 1 ≤ j.1 → ∀ᶠ n in atTop, n ∈ S → 1 ≤ (p j).eval (n : ℚ))

/-- Sum-form condition (C), again with a set selected inside each degree budget. -/
def CondCU (a : ℕ → ℝ) (U : Remainder) : Prop :=
  ∀ B : ℕ, ∃ (m : ℕ) (S : Set ℕ), S ∈ U.1 ∧
    ∃ p : Fin (m + 1) → Polynomial ℚ,
      (∀ j, ∀ᶠ n in atTop, n ∈ S →
        QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ j, ∀ n ∈ S, 1 ≤ n → ∃ z : ℤ, (p j).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ j, 1 ≤ j.1 → ∀ᶠ n in atTop, n ∈ S → 1 ≤ (p j).eval (n : ℚ)) ∧
      B ≤ ∑ j, (p j).natDegree

/-- Value-form terminating arm on a `U`-selected set at each accuracy. -/
def ArmBU (a : ℕ → ℝ) (U : Remainder) : Prop :=
  ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ ∀ k : ℕ, ∃ S : Set ℕ, S ∈ U.1 ∧
    ∀ᶠ n in atTop, n ∈ S → Q.eval (n : ℚ) ≠ 0 ∧
      |a n - (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))|
        ≤ (n : ℝ) ^ (-(k : ℤ))

/-- Resolution at a free ultrafilter. -/
def ResolvedU (a : ℕ → ℝ) (U : Remainder) : Prop :=
  ArmBU a U ∨ ((∀ m, ArmAU a U m) ∧ CondCU a U)

/-- The β-resolution space. -/
def SBeta : Set (ℕ → ℝ) :=
  {a | ∀ U : Remainder, ResolvedU a U}

/-
Canonicity kernel: two tracking polynomials at the same ultrafilter and depth
coincide.  Their selected sets intersect in an infinite set, where eventual tracking
pins both polynomials.
-/
theorem armAU_polynomial_canonical
    {a : ℕ → ℝ} {U : Remainder} {m : ℕ}
    {S S' : Set ℕ} (hS : S ∈ U.1) (hS' : S' ∈ U.1)
    {p p' : Fin (m + 1) → Polynomial ℚ}
    (hp : ∀ j, ∀ᶠ n in atTop, n ∈ S →
      QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ))
    (hp' : ∀ j, ∀ᶠ n in atTop, n ∈ S' →
      QPCF.realPQ j.1 (a n) = (((p' j).eval (n : ℚ) : ℚ) : ℝ)) :
    p = p' := by
  -- By definition of $p$ and $p'$, we know that for all $j$, $p j = p' j$.
  apply funext
  intro j
  apply QPCF.part3_polynomial_pinning;
  convert Set.Infinite.diff ( QPCF.Beta.mem_infinite U ( Filter.inter_mem hS hS' ) ) ( Set.finite_le_nat ( Classical.choose ( Filter.eventually_atTop.mp ( hp j |> Filter.Eventually.and <| hp' j ) ) ) ) using 1;
  intro n hn; have := Classical.choose_spec ( Filter.eventually_atTop.mp ( hp j |> Filter.Eventually.and <| hp' j ) ) n ( le_of_not_ge hn.2 ) ; aesop;

end QPCF.Beta