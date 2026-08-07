import Mathlib
import RequestProject.RealCF
import RequestProject.PolyCont

/-!
# Hypotheses (H1), (H2) of Theorem 1.3

We record the hypotheses of the Converse Governance theorem as Lean predicates,
and derive the polynomial leading-coefficient positivity (`hlead`) used in §3.
-/

namespace ConverseGov

open scoped Classical
open Polynomial Filter

/-- Real value of a rational polynomial at a natural number `n` (the coercion of
`q.eval (n : ℚ)` to `ℝ`). -/
noncomputable def pev (q : Polynomial ℚ) (n : ℕ) : ℝ := ((q.eval (n : ℚ) : ℚ) : ℝ)

/-- A polynomial takes integer values on the positive integers. -/
def IntValued (q : Polynomial ℚ) : Prop := ∀ n : ℕ, 0 < n → ∃ z : ℤ, q.eval (n : ℚ) = z

/-- Hypothesis (H1) of Theorem 1.3: at every depth `m` the `m`-th partial quotient
of `a_n` is eventually a fixed rational polynomial `p_m` (integer-valued, and
`≥ 1` eventually when `m ≥ 1`); in particular the complete quotients exist for
large `n`. -/
structure H1 (a : ℕ → ℝ) (p : ℕ → Polynomial ℚ) : Prop where
  /-- Each `p_m` is integer-valued on positive integers. -/
  intValued : ∀ m, IntValued (p m)
  /-- For `m ≥ 1`, `p_m(n) ≥ 1` for all large `n`. -/
  ge_one : ∀ m, 1 ≤ m → ∀ᶠ n in atTop, (1 : ℚ) ≤ (p m).eval (n : ℚ)
  /-- For every `m`, eventually the complete quotients `y_0,…,y_{m+1}` of `a_n`
  exist and `PQ_m(a_n) = p_m(n)`. -/
  pq_eq : ∀ m, ∀ᶠ n in atTop,
      cqDef (a n) (m + 1) ∧ ((PQ (a n) m : ℚ) = (p m).eval (n : ℚ))

/-- Hypothesis (H2): `deg p_m ≥ 1` for infinitely many `m`. -/
def H2 (p : ℕ → Polynomial ℚ) : Prop := {m : ℕ | 1 ≤ (p m).natDegree}.Infinite

/-
From (H1): each `p_m` with `m ≥ 1` has positive leading coefficient.
-/
lemma hlead_of_H1 {a : ℕ → ℝ} {p : ℕ → Polynomial ℚ} (h : H1 a p) :
    ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff := by
  intro m hm
  by_contra h_neg
  have h_leading_coeff_nonpos : (p m).leadingCoeff ≤ 0 := by
    exact le_of_not_gt h_neg;
  have := h.ge_one m hm;
  have h_tendsto_atBot : Filter.Tendsto (fun x : ℝ => Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (p m))) Filter.atTop Filter.atBot := by
    by_cases h_deg : (p m).natDegree = 0;
    · rw [ Polynomial.eq_C_of_natDegree_eq_zero h_deg ] at this h_leading_coeff_nonpos ⊢;
      simp +zetaDelta at *;
      exact absurd ( this.choose_spec _ le_rfl ) ( by linarith );
    · rw [ Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos ];
      rw [ Polynomial.degree_map, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ] <;> norm_num;
      · exact ⟨ Polynomial.natDegree_pos_iff_degree_pos.mp ( Nat.pos_of_ne_zero h_deg ), h_leading_coeff_nonpos ⟩;
      · aesop;
  have h_contradiction : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Polynomial.eval (n : ℝ) (Polynomial.map (algebraMap ℚ ℝ) (p m)) := by
    simp_all +decide [ Polynomial.eval_map ];
    exact ⟨ ⌈this.choose⌉₊, fun n hn => mod_cast this.choose_spec n ( Nat.le_of_ceil_le hn ) ⟩;
  exact absurd ( h_contradiction.and ( h_tendsto_atBot.eventually ( Filter.eventually_lt_atBot 1 ) |> Filter.Eventually.natCast_atTop ) ) fun h => by obtain ⟨ n, hn₁, hn₂ ⟩ := h.exists; linarith;

end ConverseGov