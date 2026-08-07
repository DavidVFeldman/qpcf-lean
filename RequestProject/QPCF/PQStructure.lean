import RequestProject.QPCF.PerResidueStability

/-!
# Partial-quotient structure of governed sequences (forward direction)

This file records the *honest, provable* connection between the machine-checked main
isomorphism (stated over the governance ring, Definition 3.1) and the paper's
description of the sequence space in terms of **continued fractions with asymptotically
quasi-polynomial partial quotients** (Definition 3.2, case (A)).

The result proved here is the **forward** direction:

> If `a` is governed by an *irrational* Laurent series `L` (this covers every flagship
> example of the paper — `R_N`, `cos(1/n)`, `((n+1)/n)^α`), then there is an adapted
> residue schedule `β` such that at every continued-fraction depth `m`, on its residue
> class, the integer partial quotient `⌊realPQ m (a n)⌋` eventually **equals a genuine
> quasi-polynomial** in `n` (`realPQ_floor_quasiPoly_on_class`).

That is precisely Definition 3.2 case (A).  It is a direct consequence of the verified
per-residue stability theorem (`per_residue_stability`, Theorem 3.6′) together with the
observation that the branch floor value `bfloorVal` is itself a quasi-polynomial
(`bfloorVal_isQuasiPoly`, a specialization of Lemma 2.2 `floor_isQuasiPoly`).

The *converse* direction (Definition 3.2 ⟹ governance, the corrected Proposition 3.7)
requires new continued-fraction convergent theory not in Mathlib and is not established
here; see `REMAINS_TO_VERIFY.md`.

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-
**Lemma 2.2, branch form.**  The branch floor value `n ↦ ⌊bfloorVal F D r n⌋` is a
quasi-polynomial.  Indeed `bfloorVal F D r n = pvalQ F 0 n - c` where `c` is a constant
depending only on `(F, D, r)`, and `pvalQ F 0 n = P.eval n` for a fixed `P ∈ ℚ[x]`
(`exists_poly_pvalQ_zero`); hence `⌊bfloorVal F D r n⌋ = ⌊(P - C c).eval n⌋`, which is a
quasi-polynomial by `floor_isQuasiPoly`.
-/
theorem bfloorVal_isQuasiPoly (F : ℚ⸨X⸩) (D r : ℕ) :
    IsQuasiPoly (fun n => ⌊(bfloorVal F D r n : ℚ)⌋) := by
  obtain ⟨ P, hP ⟩ := QPCF.exists_poly_pvalQ_zero F;
  obtain ⟨ D, hD, g, hg ⟩ := QPCF.floor_isQuasiPoly ( P - Polynomial.C ( bconst F D r + if bcorr F D r then 1 else 0 ) );
  use D, hD, g;
  simp_all +decide [ bfloorVal ];
  convert hg using 3 ; split_ifs <;> simp +decide [ sub_sub ]

/-- **A1 (per-residue stability, packaged).**  If `a` is governed by an irrational `L`,
then along an adapted residue schedule its depth-`m` real partial quotient eventually
equals the branch formal-floor value `bfloorVal (β.tower m) …` on the class.  This is a
direct repackaging of `per_residue_stability` with the branch supplied by
`exists_adapted_branch`. -/
theorem realPQ_eq_bfloorVal_on_class
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m : ℕ,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b m [MOD β.Ds m] →
        realPQ m (a n) = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨β, -⟩ := exists_adapted_branch L S hS
  exact ⟨β, fun m => (β.per_residue_stability hL a hgov m) m le_rfl⟩

/-- **Forward direction of the partial-quotient characterization (Definition 3.2, case
(A)).**  A sequence governed by an irrational Laurent series is a continued fraction
whose integer partial quotients are, on each residue class of an adapted modulus schedule,
eventually equal to a genuine quasi-polynomial in `n`.

This is the honest, machine-checked forward half of the paper's identification of the
sequence space with the governance ring.  It applies to every flagship example of the
paper (each is governed by a single irrational series). -/
theorem realPQ_floor_quasiPoly_on_class
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m : ℕ,
      ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
        ∀ᶠ n : ℕ in atTop, n ≡ β.b m [MOD β.Ds m] → ⌊realPQ m (a n)⌋ = g n := by
  obtain ⟨β, hβ⟩ := realPQ_eq_bfloorVal_on_class hL a hgov S hS
  refine ⟨β, fun m => ⟨fun n => ⌊(bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ)⌋,
    bfloorVal_isQuasiPoly _ _ _, ?_⟩⟩
  filter_upwards [hβ m] with n hn hclass
  rw [hn hclass]
  exact_mod_cast rfl

/-! ############################################################################
    ##  Strengthening: the forward image lands in the *corrected* Definition 3.2
    ##  space — genuine per-class polynomials, integrality, and the √2-excluding
    ##  degree-growth clause (C).  Strictly forward (governance ⟹ PQ structure);
    ##  independent of the converse bridge obligations P4/P5.
    ############################################################################ -/

/-- Canonical polynomial whose evaluation at `n` reproduces the polynomial-part
Poincaré value `pvalQ F 0 n`.  This is the explicit witness of
`exists_poly_pvalQ_zero`, made into a named definition so its degree is accessible. -/
noncomputable def pvalPoly (F : ℚ⸨X⸩) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc F.order 0, Polynomial.C (F.coeff k) * Polynomial.X ^ (-k).toNat

theorem pvalQ_eq_pvalPoly_eval (F : ℚ⸨X⸩) (n : ℕ) :
    pvalQ F 0 n = (pvalPoly F).eval (n : ℚ) := by
  unfold QPCF.pvalQ QPCF.pvalPoly;
  rw [ Polynomial.eval_finset_sum, finsum_eq_sum_of_support_subset ];
  congr! 1;
  · cases ‹ℤ› <;> aesop;
  · intro k hk; by_cases hk' : k ≤ 0 <;> simp_all +decide [ Function.support ] ;
    exact le_of_not_gt fun h => hk.1 <| F.coeff_eq_zero_of_lt_order h

/-- The per-class branch floor **polynomial**: the genuine `ℚ[X]` whose evaluation at
`n` equals the branch floor value `bfloorVal F D r n` (Definition 3.2, case (A)).  It is
`pvalPoly F` shifted by the branch's rational floor constant. -/
noncomputable def bfloorPoly (F : ℚ⸨X⸩) (D r : ℕ) : Polynomial ℚ :=
  pvalPoly F - Polynomial.C (bconst F D r + if bcorr F D r then 1 else 0)

theorem bfloorVal_eq_bfloorPoly_eval (F : ℚ⸨X⸩) (D r n : ℕ) :
    (bfloorVal F D r n : ℚ) = (bfloorPoly F D r).eval (n : ℚ) := by
  unfold bfloorVal bfloorPoly; simp +decide [ pvalQ_eq_pvalPoly_eval ] ; ring;
  split_ifs <;> simp +decide [ * ]

/-
At every position `d ≥ 1` the branch-floor and `pvalPoly` coefficients agree
(the branch shift only moves the constant term).
-/
theorem bfloorPoly_coeff_of_pos (F : ℚ⸨X⸩) (D r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (bfloorPoly F D r).coeff d = (pvalPoly F).coeff d := by
  unfold bfloorPoly; aesop

/-
The coefficient of `pvalPoly F` at the top pole degree `(-F.order)` is the
non-vanishing leading coefficient `F.coeff F.order`.
-/
theorem pvalPoly_coeff_neg_order (F : ℚ⸨X⸩) (hord : F.order ≤ 0) :
    (pvalPoly F).coeff (-F.order).toNat = F.coeff F.order := by
  by_cases h : F.coeff F.order = 0 <;> simp_all +decide [ pvalPoly ];
  rw [ Finset.sum_eq_single ( HahnSeries.order F ) ] <;> norm_num;
  · grind;
  · grind +qlia

/-
**Degree lower bound at a pole depth.**  If `F` has a genuine pole
(`F.order < 0`, so `F ≠ 0`), its branch floor polynomial is non-constant.
-/
theorem bfloorPoly_natDegree_pos (F : ℚ⸨X⸩) (D r : ℕ) (hF : F ≠ 0)
    (hord : F.order < 0) :
    1 ≤ (bfloorPoly F D r).natDegree := by
  by_contra h_contra;
  have h_coeff : (bfloorPoly F D r).coeff (-F.order).toNat ≠ 0 := by
    rw [ bfloorPoly_coeff_of_pos F D r ( by omega ) ];
    rw [ pvalPoly_coeff_neg_order F ( le_of_lt hord ) ] ; exact HahnSeries.coeff_order_ne_zero hF;
  exact h_coeff ( Polynomial.coeff_eq_zero_of_natDegree_lt <| by linarith [ show ( -F.order ).toNat ≥ 1 from by omega ] )

/-
**Condition (C) — the √2-excluding degree-growth clause, forward direction.**
Along any branch datum of an irrational `L`, the branch floor polynomials have
unboundedly growing total degree: for every `B` there is a depth `M` with
`B ≤ ∑_{j ≤ M} natDegree (p j)`.  This is a direct consequence of
`btower_order_infinitely_neg` (infinitely many pole depths), each contributing at
least `1` to the degree sum via `bfloorPoly_natDegree_pos`.
-/
theorem branch_degree_growth (hL : ¬ IsRat L) (β : BranchDatum L) (B : ℕ) :
    ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M + 1),
      (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).natDegree := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T.card = B ∧ ∀ m ∈ T, (β.tower m).order < 0 := by
    have := β.btower_order_infinitely_neg hL;
    have := this.exists_subset_card_eq B; tauto;
  use T.sup id;
  refine' le_trans _ ( Finset.sum_le_sum_of_subset ( show T ⊆ Finset.range ( T.sup id + 1 ) from fun x hx => Finset.mem_range_succ_iff.mpr ( Finset.le_sup ( f := id ) hx ) ) );
  refine' le_trans _ ( Finset.sum_le_sum fun x hx => show ( bfloorPoly ( β.tower x ) ( β.Ds x ) ( β.b x ) |> Polynomial.natDegree ) ≥ 1 from _ );
  · aesop;
  · apply bfloorPoly_natDegree_pos;
    · exact fun h => by simpa [ h ] using hT.2 x hx;
    · exact hT.2 x hx

/-- **Strengthened forward direction (corrected Definition 3.2, case (A) + (C)).**
A sequence governed by an irrational Laurent series `L` admits an adapted modulus
schedule `D` and residue thread `b` together with genuine per-depth partial-quotient
polynomials `p m ∈ ℚ[X]` such that:

* (case A) on its residue class the depth-`m` real partial quotient *equals the
  polynomial* `p m` evaluated at `n` (not merely a floor of a quasi-polynomial);
* (integrality) `p m` takes integer values on the class (Definition 3.2);
* (condition C) the partial-quotient degrees sum to `∞` — the degree-growth clause
  that excludes the `√2` counterexample and makes the corrected Definition 3.2 space
  equal to the governance ring.

This is the honest, machine-checked forward half of the paper's identification,
strengthened to land in the *corrected* Definition 3.2 space.  It is strictly the
forward direction (governance ⟹ partial-quotient structure) and is independent of the
converse bridge obligations. -/
theorem realPQ_corrected_def_3_2_forward
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) :
    ∃ (D b : ℕ → ℕ) (p : ℕ → Polynomial ℚ),
      (∀ m, 0 < D m) ∧
      (∀ m, D m ∣ D (m + 1)) ∧
      (∀ m, ∀ᶠ n : ℕ in atTop,
          n ≡ b m [MOD D m] → realPQ m (a n) = (((p m).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ m, ∀ n : ℕ, 1 ≤ n → n ≡ b m [MOD D m] →
          ∃ z : ℤ, (p m).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ B : ℕ, ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M + 1), (p j).natDegree) := by
  obtain ⟨β, -⟩ := exists_adapted_branch L (Set.univ) Set.infinite_univ
  refine ⟨β.Ds, β.b, fun m => bfloorPoly (β.tower m) (β.Ds m) (β.b m),
    β.hDpos, β.hdvd, ?_, ?_, ?_⟩
  · intro m
    filter_upwards [(β.per_residue_stability hL a hgov m) m le_rfl] with n hn hclass
    rw [hn hclass, bfloorVal_eq_bfloorPoly_eval]
  · intro m n hn hclass
    obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper m) (β.b m) hn hclass
    exact ⟨z, by rw [← bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · exact fun B => branch_degree_growth hL β B

end QPCF