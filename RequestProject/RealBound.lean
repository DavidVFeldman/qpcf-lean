import Mathlib
import RequestProject.Continuants
import RequestProject.RealCF
import RequestProject.PolyCont
import RequestProject.Setup

/-!
# The real approximation bound (§4 of the document)

Proposition 4.1: the real error estimate `|a_n - C_m(a_n)| ≤ 1/Q_m(n)^2 ≤ c_m n^{-2e_m}`.

The key link is that the real continuants of `a_n` equal `P_m(n), Q_m(n)` for large
`n` (naturality of continuants under the evaluation homomorphism, Lemma 3.3).
-/

namespace ConverseGov

open scoped Classical
open Polynomial Filter Asymptotics

variable {a : ℕ → ℝ} {p : ℕ → Polynomial ℚ}

/-- The evaluation-and-cast ring homomorphism `ℚ[X] → ℝ`, `q ↦ (q(n) : ℝ)`. -/
noncomputable def evalCast (n : ℕ) : Polynomial ℚ →+* ℝ :=
  (algebraMap ℚ ℝ).comp (Polynomial.evalRingHom (n : ℚ))

@[simp] lemma evalCast_apply (n : ℕ) (q : Polynomial ℚ) : evalCast n q = pev q n := by
  simp [evalCast, pev, Polynomial.evalRingHom]

/-
**Lemma 3.3 (link).** For large `n`, the real continuants of `a_n` coincide with
the polynomial continuants evaluated at `n`, and the complete quotients exist.
-/
lemma cont_link (h1 : H1 a p) (m : ℕ) :
    ∀ᶠ n in atTop,
      hC (bR (a n)) m = pev (hC p m) n ∧ kC (bR (a n)) m = pev (kC p m) n ∧
        cqDef (a n) (m + 1) := by
  -- By hypothesis `h1`, we know that for each `j ≤ m`, `PQ (a n) j` agrees with `p j` for large `n`.
  have h_pq : ∀ j ≤ m, ∀ᶠ n in atTop, (PQ (a n) j : ℚ) = (p j).eval (n : ℚ) := by
    intro j hj; have := h1.pq_eq j; simp_all +decide [ PQ ] ;
    exact ⟨ this.choose, fun n hn => this.choose_spec n hn |>.2 ⟩;
  -- By hypothesis `h1`, we know that for each `j ≤ m`, `cqDef (a n) (j + 1)` holds for large `n`.
  have h_cq : ∀ᶠ n in atTop, cqDef (a n) (m + 1) := by
    exact h1.pq_eq m |> fun h => h.mono fun n hn => hn.1;
  -- By hypothesis `h1`, we know that for each `j ≤ m`, `bR (a n) j` agrees with `evalCast n (p j)` for large `n`.
  have h_bR : ∀ᶠ n in atTop, ∀ j ≤ m, bR (a n) j = evalCast n (p j) := by
    simp_all +decide [ bR, evalCast ];
    choose! N hN using h_pq;
    exact ⟨ Finset.sup ( Finset.Iic m ) N, fun n hn j hj => mod_cast hN j hj n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Iic.mpr hj ) ) hn ) ⟩;
  filter_upwards [ h_cq, h_bR ] with n hn hn';
  exact ⟨ by rw [ hC_congr hn' ] ; exact hC_natural ( evalCast n ) p m ▸ rfl, by rw [ kC_congr hn' ] ; exact kC_natural ( evalCast n ) p m ▸ rfl, hn ⟩

/-
Polynomial eval lower bound: a real polynomial with positive leading coefficient
is eventually `≥ (leadingCoeff/2) · n^{natDegree}`.
-/
lemma pev_lower_bound (q : Polynomial ℚ) (hq : 0 < q.leadingCoeff) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ q.natDegree ≤ pev q n := by
  -- By Polynomial.isEquivalent_atTop_lead, we have that the polynomial q is eventually equivalent to its leading term.
  have h_equiv : Filter.Tendsto (fun x : ℝ => Polynomial.eval x (q.map (algebraMap ℚ ℝ)) / x ^ q.natDegree) Filter.atTop (nhds (Polynomial.leadingCoeff (q.map (algebraMap ℚ ℝ)))) := by
    have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq ( Polynomial.map ( algebraMap ℚ ℝ ) q );
    convert this ( Polynomial.X ^ q.natDegree ) _ using 2 <;> norm_num;
    rw [ Polynomial.degree_eq_natDegree <| by aesop_cat ];
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop, c * x ^ q.natDegree ≤ (q.map (algebraMap ℚ ℝ)).eval x := by
    have := h_equiv.eventually ( lt_mem_nhds <| show Polynomial.leadingCoeff ( Polynomial.map ( algebraMap ℚ ℝ ) q ) > Polynomial.leadingCoeff ( Polynomial.map ( algebraMap ℚ ℝ ) q ) / 2 by linarith [ show 0 < Polynomial.leadingCoeff ( Polynomial.map ( algebraMap ℚ ℝ ) q ) from by simpa [ Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero, hq.ne' ] using hq ] );
    exact ⟨ Polynomial.leadingCoeff ( Polynomial.map ( algebraMap ℚ ℝ ) q ) / 2, half_pos <| by simpa [ Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero, hq.ne' ] using hq, this.and ( Filter.eventually_gt_atTop 0 ) |> fun h => h.mono fun x hx => by rw [ lt_div_iff₀ ( pow_pos hx.2 _ ) ] at hx; linarith ⟩;
  use c;
  simp_all +decide [ pev ];
  obtain ⟨ a, ha ⟩ := hc.2; exact ⟨ ⌈a⌉₊, fun n hn => by simpa [ Polynomial.aeval_def ] using ha n <| Nat.le_of_ceil_le hn ⟩ ;

/-
**Proposition 4.1 (Real error estimate).**
-/
lemma real_err_bound (h1 : H1 a p) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      |a n - pev (hC p m) n / pev (kC p m) n| ≤ 1 / (pev (kC p m) n) ^ 2 ∧
        1 / (pev (kC p m) n) ^ 2 ≤ c * (n : ℝ) ^ (-(2 * (edeg p m) : ℤ)) := by
  have h_leading_coeff : 0 < Polynomial.leadingCoeff (kC p m) := by
    exact Q_lead_pos ( hlead_of_H1 h1 ) m;
  obtain ⟨c, hc_pos, hc_bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (edeg p m) ≤ pev (kC p m) n := by
    convert pev_lower_bound ( kC p m ) h_leading_coeff using 1;
  refine' ⟨ 1 / c ^ 2, by positivity, _ ⟩;
  filter_upwards [ hc_bound, Filter.eventually_gt_atTop 0, cont_link h1 m ] with n hn hn' hn'';
  constructor;
  · convert err_bound hm hn''.2.2 using 1;
    · rw [ hn''.1, hn''.2.1 ];
    · rw [ hn''.2.1 ];
  · rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> norm_cast <;> norm_num;
    · rw [ inv_mul_eq_div, le_div_iff₀ ] <;> norm_cast <;> norm_num;
      · convert pow_le_pow_left₀ ( by positivity ) hn 2 using 1 ; ring;
      · positivity;
    · exact sq_pos_of_pos ( lt_of_lt_of_le ( by positivity ) hn );
    · positivity

/-
Corollary of Prop 4.1 in `IsBigO` form, used in the transfer.
-/
lemma real_err_isBigO (h1 : H1 a p) (m : ℕ) (hm : 1 ≤ m) :
    (fun n => a n - pev (hC p m) n / pev (kC p m) n)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(2 * (edeg p m) : ℤ))) := by
  obtain ⟨ c, hc₀, hc ⟩ := real_err_bound h1 m hm;
  refine' Asymptotics.IsBigO.of_bound c _;
  filter_upwards [ hc ] with n hn using le_trans hn.1 ( le_trans hn.2 ( mul_le_mul_of_nonneg_left ( le_abs_self _ ) hc₀.le ) )

end ConverseGov