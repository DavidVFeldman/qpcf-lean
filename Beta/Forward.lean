import Beta.ForwardIrrational

/-!
# β₂ forward direction

The terminating arm uses the member set supplied by `GovAtU` at each requested
order.  The irrational arm is imported unchanged from β₁.
-/

namespace QPCF.Beta

open Filter Topology
open scoped BigOperators LaurentSeries

set_option autoImplicit false

/-
A terminating Laurent continued fraction governed at `U` yields the
value-form rational arm on `U`-selected sets.
-/
theorem beta_armB_of_termination
    {L : ℚ⸨X⸩} {a : ℕ → ℝ} {U : Remainder}
    (hgov : GovAtU U L a) (d : ℕ) (hnd : QPCF.CFNondegThrough L d)
    (hterm : QPCF.fFract L d = 0) :
    ArmBU a U := by
  obtain ⟨ P, Q, hQ, h ⟩ := QPCF.terminating_eq_polyExpansion_div L d hnd hterm;
  -- By definition of `GovAtU`, for any `k`, there exists a constant `C` such that the error term is bounded by `C * n^(-(k+1))`.
  have h_error_bound : ∀ k : ℕ, ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧ |a n - (P.eval (n : ℚ) / Q.eval (n : ℚ) : ℝ)| ≤ C * (n : ℝ) ^ (-(k + 1) : ℤ)} ∈ U.1 := by
    intro k
    obtain ⟨C, hC⟩ := hgov k;
    obtain ⟨ D, hD ⟩ := QPCF.ratSeq_governs_expansion P Q hQ k;
    refine' ⟨ C + D, _ ⟩;
    have h_inter : {n : ℕ | 1 ≤ n ∧ |a n - pval L k n| ≤ C * (n : ℝ) ^ (-(k + 1) : ℤ)} ∩ {n : ℕ | 1 ≤ n ∧ |(P.eval (n : ℚ) / Q.eval (n : ℚ) : ℝ) - pval L k n| ≤ D * (n : ℝ) ^ (-(k + 1) : ℤ)} ∈ U.1 := by
      refine' Filter.inter_mem hC _;
      rw [ Filter.eventually_atTop ] at hD;
      obtain ⟨ N, hN ⟩ := hD;
      exact Filter.mem_of_superset ( U.1.compl_mem_iff_notMem.mpr <| finite_not_mem U <| Set.finite_le_nat N ) fun n hn => ⟨ Nat.pos_of_ne_zero fun h => by aesop, by simpa [ h ] using hN n <| le_of_not_ge fun h => hn <| by aesop ⟩;
    refine' Filter.mem_of_superset h_inter _;
    simp +contextual [ Set.subset_def, abs_sub_le_iff ];
    grind;
  refine' ⟨ P, Q, hQ, fun k => _ ⟩;
  obtain ⟨ C, hC ⟩ := h_error_bound k;
  refine' ⟨ _, hC, _ ⟩;
  have hQ_nonzero : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) ≠ 0 := by
    exact ( Q.roots.toFinset.finite_toSet.bddAbove.elim fun N hN => Filter.eventually_atTop.mpr ⟨ ⌊N⌋₊ + 1, fun n hn => by exact fun h => not_lt_of_ge ( hN <| by aesop ) <| Nat.lt_of_floor_lt hn ⟩ );
  filter_upwards [ hQ_nonzero, Filter.eventually_gt_atTop ⌈C⌉₊ ] with n hn hn' ; norm_cast at * ; simp_all +decide [ zpow_add₀, zpow_neg ];
  intro hn₁ hn₂; refine le_trans hn₂ ?_; rw [ mul_inv_le_iff₀ ( by positivity ) ] ; ring_nf; norm_cast;
  simpa [ mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( zero_lt_one.trans_le hn₁ ) ] using Nat.le_ceil C |> le_trans <| mod_cast by nlinarith [ pow_pos ( zero_lt_one.trans_le hn₁ ) k ] ;

/-
Rational values of a β-governing family satisfy the terminating arm.
-/
theorem beta_forward_rational
    (F : C(Remainder, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovBeta F a)
    (U : Remainder) (hrat : QPCF.IsRat (F U)) :
    ArmBU a U := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, QPCF.fFract (F U) d = 0 :=
    (QPCF.terminates_iff_isRat_uncond).2 hrat
  contrapose! hd;
  induction' d using Nat.strong_induction_on with d ih;
  exact fun h => hd <| beta_armB_of_termination ( hgov U ) d ( fun m hm => ih m hm ) h

/-
β₂ assembled forward theorem: every governed sequence is resolved at every
free ultrafilter.
-/
theorem beta_forward
    (F : C(Remainder, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovBeta F a) :
    ∀ U : Remainder, ResolvedU a U := by
  intro U
  by_cases hrat : QPCF.IsRat (F U);
  · exact Or.inl <| beta_forward_rational F a hgov U hrat;
  · exact Or.inr ( beta_forward_irrational F a hgov U hrat )

end QPCF.Beta