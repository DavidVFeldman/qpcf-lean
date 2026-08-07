import Mathlib

/-!
# Analytic layer, part 3: reusable converse lemmas

This file starts the new-name Part 3 development with the two reusable algebraic/
analytic lemmas.  It deliberately makes no positive-degree assumption: tracked
partial quotients may be constant, so any later convergent-limit proof must use the
sum-growth hypothesis `CondC` rather than a per-depth order shortcut.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators

/-
**Lemma 1.1 (pinning).** Two rational polynomials agreeing at every point of an
infinite set of natural numbers are equal.  Arithmetic progressions are the intended
application; this statement is made once at the more reusable exact strength.
-/
theorem part3_polynomial_pinning (P Q : Polynomial ℚ) (S : Set ℕ)
    (hS : S.Infinite) (h : ∀ n ∈ S, P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  exact Polynomial.eq_of_infinite_eval_eq P Q ( Set.Infinite.mono ( by aesop ) ( hS.image fun n => by aesop ) )

/-
**Lemma 3.1 (expansion order from evaluation decay), degree form.** If `P/Q` is
`O(n⁻ᴰ)` along a frequently occurring set of positive integers, then either its
numerator vanishes or its degree at infinity is at least `D`.  This is exactly the
strength needed in the later coherence interfaces.
-/
theorem expansion_order_of_eval_decay
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0) (D : ℕ) (C : ℝ) (S : Set ℕ)
    (hS : ∃ᶠ n : ℕ in atTop, n ∈ S)
    (hdecay : ∀ᶠ n : ℕ in atTop, n ∈ S →
      |(((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤
        C * (n : ℝ) ^ (-(D : ℤ))) :
    P = 0 ∨ P.natDegree + D ≤ Q.natDegree := by
  -- Assume that $P$ is not the zero polynomial and that $P.natDegree + D \leq Q.natDegree$ does not hold.
  by_contra h_contra
  push_neg at h_contra
  obtain ⟨hP_nonzero, hP_deg⟩ : P ≠ 0 ∧ P.natDegree + D > Q.natDegree := by
    tauto;
  -- Use the decay hypothesis to bound away from zero for large n. We want to show that $|P(n)| / |Q(n)|$ is eventually greater than $C * n^{-D}$.
  have h_bound : ∀ᶠ (n : ℕ) in atTop, n ∈ S → abs ((P.eval (n : ℚ)) / (Q.eval (n : ℚ))) > C * ((n : ℝ) ^ (-(D : ℤ))) := by
    -- Use the fact that $|P(n)| / |Q(n)|$ grows without bound as $n$ increases.
    have h_bound : Filter.Tendsto (fun n : ℕ => abs ((P.eval (n : ℚ)) / (Q.eval (n : ℚ))) * (n : ℝ) ^ D) Filter.atTop Filter.atTop := by
      have h_bound : Filter.Tendsto (fun n : ℕ => abs ((P.eval (n : ℚ)) / (Q.eval (n : ℚ))) * (n : ℚ) ^ D) Filter.atTop Filter.atTop := by
        have h_deg : Polynomial.degree (P * Polynomial.X ^ D) > Polynomial.degree Q := by
          simp_all +decide [ Polynomial.degree_eq_natDegree ];
          norm_cast
        have h_bound : Filter.Tendsto (fun n : ℕ => abs ((P * Polynomial.X ^ D).eval (n : ℚ)) / abs (Q.eval (n : ℚ))) Filter.atTop Filter.atTop := by
          have := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt ( P * Polynomial.X ^ D ) Q h_deg;
          simpa only [ abs_div ] using this hQ |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop;
        simp_all +decide [ abs_div, abs_mul, div_mul_eq_mul_div ];
      rw [ Filter.tendsto_atTop_atTop ] at *;
      intro b; rcases exists_rat_gt b with ⟨ q, hq ⟩ ; rcases h_bound q with ⟨ i, hi ⟩ ; exact ⟨ i, fun n hin => by exact le_trans ( mod_cast hq.le ) ( mod_cast hi n hin ) ⟩ ;
    filter_upwards [ h_bound.eventually_gt_atTop C, Filter.eventually_gt_atTop 0 ] with n hn hn' ; intro hn'' ; simp_all +decide [zpow_neg, mul_comm, div_eq_mul_inv];
    rwa [ ← div_eq_mul_inv, div_lt_iff₀' ( by positivity ) ];
  contrapose! hS; simp_all +decide [ Filter.eventually_atTop ] ;
  exact ⟨ Max.max hdecay.choose h_bound.choose, fun n hn hns => not_lt_of_ge ( hdecay.choose_spec n ( le_trans ( le_max_left _ _ ) hn ) hns ) ( h_bound.choose_spec n ( le_trans ( le_max_right _ _ ) hn ) hns ) ⟩

end QPCF
