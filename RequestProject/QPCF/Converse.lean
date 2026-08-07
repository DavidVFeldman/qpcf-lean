import Forward.CaseB

/-!
# Lemma 4.1 (terminating branch is governed) and the corrected case-B converse

This file supplies the *new converse content* for the corrected case-B predicate
`CaseB' = TerminatesAt ∨ CaseB` (`Forward/CaseB.lean`):

* **Lemma 4.1** `terminatesAt_converse` — the terminating branch is governed by a rational
  Laurent series (the `(B1)` convergent `P_M/Q_M`, via the fundamental continued-fraction
  identity).  This is the short port of the converse chain's exact-termination argument.
* **`caseB'_converse`** — `CaseB' ⟹ ∃ g, IsRat g ∧ GovernsOn …`, dispatching both
  disjuncts: `terminatesAt_converse` for `TerminatesAt`, and the certified `caseB_converse`
  for the super-polynomial `CaseB`.

The *same* `CaseB'` predicate that appears here in the converse also feeds `S_CF`
(`CorrectedDef32AB`) and the forward split (`Forward/ForwardSplit.lean`).
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-
**Crux of Lemma 4.1 (exact convergent value at the termination depth).**  For a real
`x` whose real continued fraction is non-degenerate below depth `d` (`Int.fract
(realGaussIter j x) ≠ 0` for `j < d`) and terminates at depth `d` (`Int.fract
(realGaussIter d x) = 0`), the value `x` equals its depth-`d` convergent exactly, in
un-divided form `x · Q = P` with `P = contNum`, `Q = contDen` of the real partial
quotients `realPQ · x`, and the denominator continuant is `≥ 1`.
-/
theorem realValue_exact_of_terminates (x : ℝ) (d : ℕ)
    (hd : Int.fract (realGaussIter d x) = 0)
    (hnd : ∀ j < d, Int.fract (realGaussIter j x) ≠ 0) :
    x * contDen (fun j => realPQ j x) (d + 1) = contNum (fun j => realPQ j x) (d + 1)
      ∧ 1 ≤ contDen (fun j => realPQ j x) (d + 1) := by
  obtain rfl | hd := eq_or_ne d 0;
  · unfold realPQ; simp +decide [ Int.fract_eq_iff ] at hd ⊢; aesop;
  · obtain ⟨ e, rfl ⟩ := Nat.exists_eq_succ_of_ne_zero hd;
    apply And.intro;
    · convert cont_value ( fun j => realPQ j x ) ( fun j => realGaussIter j x ) e _ _ using 1;
      · rw [ show realGaussIter ( e + 1 ) x = ( ⌊realGaussIter ( e + 1 ) x⌋ : ℝ ) by linarith [ Int.fract_add_floor ( realGaussIter ( e + 1 ) x ) ] ] ; norm_num [ contDen_succ2 ];
        exact Or.inl ( mul_comm _ _ );
      · rw [ contNum_succ2 ];
        rw [ mul_comm, realPQ ];
        rw [ Int.fract_eq_iff ] at * ; aesop;
      · intro j hj; specialize hnd j ( Nat.lt_succ_of_le hj ) ; simp_all +decide [ realGaussIter_succ_fract, realPQ ] ;
      · intro j hj; by_cases hj' : j = e + 1 <;> simp_all +decide [ Nat.lt_succ_iff ] ;
        · exact fun h => hnd e le_rfl <| by simp_all +decide [ realGaussIter_succ_fract ] ;
        · exact fun h => hnd j ( Nat.le_of_lt_succ ( lt_of_le_of_ne hj hj' ) ) ( by simp +decide [ h ] );
    · apply (contDen_facts (fun j => realPQ j x) (e + 1) (fun j hj1 hj2 => ?_)).right;
      convert one_le_realPQ_of_succ_ne_zero x ( j - 1 ) _ using 1;
      · lia;
      · grind +suggestions

/-
**Lemma 4.1 (terminating branch is governed).**
If `TerminatesAt a D r M` holds on the class `{n | n % D = r}`, then `a` is governed on
that class by a *rational* Laurent series `g`.

Mathematically: `(B1)` pins each `realPQ j (a n) = P_j(n)` (a fixed integer-valued
polynomial) for `j ≤ M` eventually on the class, and `(T)` makes the `M`-th real complete
quotient eventually integral (`Int.fract (realGaussIter M (a n)) = 0`).  The termination
depth `d` = first `j ≤ M` with `P_{j+1} ≡ 0` (equivalently the first exact-integer level)
is **eventually constant on the class**: a positive-depth real complete quotient is either
`0` (terminated) or `≥ 1`, so `realPQ (j+1) (a n) = 0` iff the `(j+1)`-st polynomial is
identically zero.  On the co-finite class `a n = P_d(n-continuant)/Q_d(n-continuant)` is a
single rational function (the `(B1)` convergent `contNum/contDen` at depth `d+1`, with
nonvanishing denominator), so `governsOn_of_ratApprox` governs `a` (exact error, hence
`o(n^{-k})` for all `k`).

**STATUS: proved** (standard axioms only), via the crux `realValue_exact_of_terminates`
plus the eventually-constant termination-depth bookkeeping.
-/
theorem terminatesAt_converse (a : ℕ → ℝ) (D r M : ℕ) (hD : 0 < D) (hr : r < D)
    (hterm : TerminatesAt a D r M) :
    ∃ g : ℚ⸨X⸩, IsRat g ∧ GovernsOn {n : ℕ | n % D = r} g a := by
  -- Choose the largest index $d$ such that $realPQ (d + 1) (a n) = 0$ eventually on the class.
  obtain ⟨d, hdM, hdlt, hdstop⟩ : ∃ d, d ≤ M ∧ (∀ j < d, ∀ᶠ n in atTop, n % D = r → realPQ (j + 1) (a n) ≠ 0) ∧ (∀ᶠ n in atTop, n % D = r → realPQ (d + 1) (a n) = 0) := by
    -- By definition of `TerminatesAt`, there exists a depth `d` such that `realPQ (d + 1) (a n) = 0` eventually on the class.
    obtain ⟨d, hd⟩ : ∃ d ≤ M, ∀ᶠ n in atTop, n % D = r → realPQ (d + 1) (a n) = 0 := by
      have := hterm.2;
      use M;
      simp_all +decide [ realPQ ];
      obtain ⟨ N, hN ⟩ := this; use N; intros n hn hn'; specialize hN n hn hn'; simp_all +decide [ realGaussIter_succ_fract ] ;
    have h_eventually_nonzero : ∀ j < M, ∃ P : Polynomial ℚ, (∀ n : ℕ, ∃ z : ℤ, P.eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧ (∀ᶠ n : ℕ in atTop, n % D = r → realPQ (j + 1) (a n) = (((P.eval ((n : ℕ) : ℚ)) : ℚ) : ℝ)) := by
      exact fun j hj => hterm.1 ( j + 1 ) ( by linarith ) |> fun ⟨ P, hP₁, hP₂ ⟩ => ⟨ P, hP₁, hP₂ ⟩;
    choose! P hP_int hP_eq using h_eventually_nonzero;
    have h_eventually_nonzero : ∀ j < M, (∀ᶠ n in atTop, n % D = r → realPQ (j + 1) (a n) ≠ 0) ∨ (∀ᶠ n in atTop, n % D = r → realPQ (j + 1) (a n) = 0) := by
      intro j hj
      by_cases hP_zero : P j = 0;
      · exact Or.inr ( by simpa [ hP_zero ] using hP_eq j hj );
      · have h_eventually_nonzero : ∀ᶠ n in atTop, n % D = r → (P j).eval ((n : ℕ) : ℚ) ≠ 0 := by
          have h_eventually_nonzero : Set.Finite {n : ℕ | (P j).eval ((n : ℕ) : ℚ) = 0} := by
            have h_eventually_nonzero : Set.Finite {n : ℚ | (P j).eval n = 0} := by
              exact Set.Finite.subset ( P j |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by aesop;
            exact Set.Finite.subset ( h_eventually_nonzero.preimage fun n => by aesop ) fun n hn => hn;
          exact Filter.eventually_atTop.mpr ⟨ h_eventually_nonzero.bddAbove.some + 1, fun n hn hn' => fun hn'' => not_lt_of_ge ( h_eventually_nonzero.bddAbove.choose_spec hn'' ) hn ⟩;
        exact Or.inl <| by filter_upwards [ hP_eq j hj, h_eventually_nonzero ] with n hn hn' using by aesop;
    induction' d using Nat.strong_induction_on with d ih;
    by_cases h : ∃ j < d, ∀ᶠ n in atTop, n % D = r → realPQ (j + 1) (a n) = 0;
    · exact ih _ h.choose_spec.1 ⟨ by linarith [ h.choose_spec.1 ], h.choose_spec.2 ⟩;
    · exact ⟨ d, hd.1, fun j hj => Or.resolve_right ( h_eventually_nonzero j ( by linarith ) ) fun h' => h ⟨ j, hj, h' ⟩, hd.2 ⟩;
  -- By definition of $d$, we know that for all $j < d$, $realPQ (j + 1) (a n) \neq 0$ eventually on the class.
  have hPQ_ne_zero : ∀ᶠ n in atTop, n % D = r → ∀ j < d, Int.fract (realGaussIter j (a n)) ≠ 0 := by
    have hPQ_ne_zero : ∀ j < d, ∀ᶠ n in atTop, n % D = r → Int.fract (realGaussIter j (a n)) ≠ 0 := by
      intro j hj; specialize hdlt j hj; filter_upwards [ hdlt ] with n hn hn' using fun h => hn hn' <| by
        unfold realPQ; simp +decide [ h, realGaussIter_succ_fract ] ;;
    simp_all +decide [ Filter.eventually_atTop ];
    choose! a_2 ha_2 using hPQ_ne_zero;
    exact ⟨ Finset.sup ( Finset.range d ) a_2, fun n hn hn' j hj => ha_2 j hj n ( le_trans ( Finset.le_sup ( f := a_2 ) ( Finset.mem_range.mpr hj ) ) hn ) hn' ⟩;
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Polynomial ℚ, (∀ j ≤ d, ∀ᶠ n in atTop, n % D = r → realPQ j (a n) = (((P j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) ∧ (∀ j ≤ d, ∀ n : ℕ, 1 ≤ n → n % D = r → ∃ z : ℤ, (P j).eval ((n : ℕ) : ℚ) = (z : ℚ)) := by
    have := hterm.1;
    choose! P hP₁ hP₂ using this;
    exact ⟨ P, fun j hj => hP₂ j ( by linarith ), fun j hj n hn hn' => hP₁ j ( by linarith ) n ⟩;
  have h_cont : ∀ᶠ n in atTop, n % D = r → a n * contDen (fun j => realPQ j (a n)) (d + 1) = contNum (fun j => realPQ j (a n)) (d + 1) ∧ 1 ≤ contDen (fun j => realPQ j (a n)) (d + 1) := by
    filter_upwards [ hdstop, hPQ_ne_zero ] with n hn hn';
    intro hn''; have := hn hn''; simp_all +decide [ realGaussIter_succ_fract ] ;
    apply realValue_exact_of_terminates;
    · contrapose! this; simp_all +decide [ realPQ ] ;
      rw [ realGaussIter_succ_fract ] ; exact fun _ => one_le_inv₀ ( lt_of_le_of_ne ( Int.fract_nonneg _ ) ( Ne.symm this ) ) |>.2 ( Int.fract_lt_one _ |> le_of_lt ) ;
    · exact hn';
  have h_cont_eval : ∀ᶠ n in atTop, n % D = r → contNum (fun j => realPQ j (a n)) (d + 1) = (((polyContNum P (d + 1)).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) ∧ contDen (fun j => realPQ j (a n)) (d + 1) = (((polyContDen P (d + 1)).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
    have h_cont_eval : ∀ᶠ n in atTop, n % D = r → ∀ j ≤ d, realPQ j (a n) = (((P j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
      simp +zetaDelta at *;
      choose! a_2 ha_2 using hP.1;
      exact ⟨ Finset.sup ( Finset.Iic d ) a_2, fun n hn hn' j hj => ha_2 j hj n ( le_trans ( Finset.le_sup ( f := a_2 ) ( Finset.mem_Iic.mpr hj ) ) hn ) hn' ⟩;
    filter_upwards [ h_cont_eval ] with n hn hn';
    have h_cont_eval : contNum (fun j => realPQ j (a n)) (d + 1) = contNum (fun j => (((P j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (d + 1) ∧ contDen (fun j => realPQ j (a n)) (d + 1) = contDen (fun j => (((P j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (d + 1) := by
      exact ⟨ contNum_congr_lt _ _ _ fun j hj => hn hn' j ( Nat.le_of_lt_succ hj ), contDen_congr_lt _ _ _ fun j hj => hn hn' j ( Nat.le_of_lt_succ hj ) ⟩;
    convert h_cont_eval using 1;
    · rw [ contNum_eval_eq ];
    · rw [ contDen_eval_eq ];
  refine' governsOn_of_ratApprox a { n | n % D = r } ( polyContNum P ( d + 1 ) ) ( polyContDen P ( d + 1 ) ) _ _;
  · intro h; simp_all +decide [ polyContDen ] ;
    obtain ⟨ N, hN ⟩ := h_cont_eval; obtain ⟨ M, hM ⟩ := h_cont; specialize hN ( D * ( N + M + 1 ) + r ) ( by nlinarith ) ( by simp +decide [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr ] ) ; specialize hM ( D * ( N + M + 1 ) + r ) ( by nlinarith ) ( by simp +decide [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr ] ) ; simp_all +decide [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr ] ;
    linarith;
  · intro k;
    refine' ⟨ 0, _ ⟩;
    filter_upwards [ h_cont, h_cont_eval ] with n hn hn' hn'' ; simp_all +decide [ sub_eq_iff_eq_add ];
    rw [ ← hn.1, mul_div_cancel_right₀ _ ( by linarith ) ]

/-- **Corrected case-B converse.**  `CaseB' a D r M` (terminating *or* super-polynomial)
implies `a` is governed on the class `{n | n % D = r}` by a rational Laurent series.  The
terminating disjunct is `terminatesAt_converse` (Lemma 4.1); the super-polynomial disjunct
is the certified `caseB_converse` (Proposition 5.1).  The *same* `CaseB'` feeds `S_CF` and
the forward. -/
theorem caseB'_converse (a : ℕ → ℝ) (D r M : ℕ) (hD : 0 < D) (hr : r < D)
    (hcase : CaseB' a D r M) :
    ∃ g : ℚ⸨X⸩, IsRat g ∧ GovernsOn {n : ℕ | n % D = r} g a := by
  rcases hcase with hterm | hsuper
  · exact terminatesAt_converse a D r M hD hr hterm
  · exact caseB_converse a D r M hD hr hsuper

end QPCF