import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.FormalStabilityI
import RequestProject.QPCF.Lemma52

/-!
# Section 7 (Application to algebraic numbers): Theorem 7.1 (= Theorem 1.4)

This file assembles the paper's headline application, **Theorem 7.1 (Collective
unboundedness)**: for `α ∈ ℚ ∖ ℤ` and `aₙ = ((n+1)/n)^α`, and *any* infinite set
`{nᵢ} ⊂ ℤ⁺`, there are **infinitely many depths `J`** at which the family of real partial
quotients `{PQ_J(a_{nᵢ}) : i}` is unbounded.

## The formalized statement

The paper's proof is an assembly of three already-formalized ingredients:

* the governing series `L = (1+t)^α` is **irrational** (transcendental over `ℚ(t)`);
* **Lemma 5.2** (`edeg_infinitely_pos`): an irrational `L` has *infinitely many depths* `J`
  at which its `J`-th formal partial quotient has **positive degree**
  (`0 < edeg L J`, equivalently `(agaussG^[J] L).order < 0`);
* **Theorem 3.6(i)** (formal stability): the real partial quotients `PQ_J(aₙ)` eventually
  equal the *values* of the formal partial quotients, `pval (⌊Gᴶ L⌋) K n`.

`theorem_7_1` states exactly this, taking the governing series `L`, its irrationality
`hL`, the governed real sequence `a`, and — as the hypothesis `hstab` supplied by
Theorem 3.6(i) — the eventual agreement of the real partial quotients with the *arithmetic*
formal partial-quotient values `pval (afloorG (agaussG^[J] L)) K n` (the arithmetic floor
`afloorG` of `Lemma52` is the one whose degree `edeg` is counted by Lemma 5.2, so the two
ingredients are indexed compatibly).

The remaining, unformalized, step is the *concrete instantiation* for the specific family
`aₙ = ((n+1)/n)^α`: establishing that this sequence is governed by `(1+t)^α`, that
`(1+t)^α` is irrational, and the non-degeneracy inputs of Theorem 3.6(i) for it.  These are
the concrete real-analytic computations flagged as not individually formalized (the binomial
series and the transcendence of `(1+t)^α`); `theorem_7_1` isolates the combinatorial /
topological core that the paper's Section 7 actually proves on top of Sections 3, 5 and 6.

The analytic engine of the assembly is `pval_abs_tendsto_atTop_of_order_neg`: the value of a
Laurent series of **negative** `t`-adic order (a polynomial of positive degree in `n`) is
unbounded in absolute value; since any infinite `S ⊆ ℕ` is unbounded, `PQ_J` takes
arbitrarily large values on `S`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-! ## The value of a single monomial -/

/-
The Poincaré value of a monomial `single e c` at truncation order `K ≥ e` is
`c · n^{-e}`.
-/
theorem pval_single_eq (e : ℤ) (c : ℚ) (K : ℤ) (n : ℕ) (h : e ≤ K) :
    pval (HahnSeries.single e c) (K : ℤ) n = (c : ℝ) * (n : ℝ) ^ (-e) := by
  by_cases hc : c = 0;
  · aesop;
  · rw [ pval_eq_finset_sum ];
    rw [ Finset.sum_eq_single e ] <;> simp_all +decide

/-! ## Values of negative-order series are unbounded -/

/-
**Analytic core of Theorem 7.1.**  If a Laurent series `F` has negative `t`-adic order
(so its evaluation is a polynomial of *positive* degree in `n`), then `|pval F K n|` tends
to infinity.  Consequently `PQ_J` is unbounded whenever the `J`-th formal partial quotient
has positive degree.
-/
theorem pval_abs_tendsto_atTop_of_order_neg (F : ℚ⸨X⸩) (K : ℤ)
    (hord : F.order < 0) (hK : F.order ≤ K) :
    Tendsto (fun n : ℕ => |pval F (K : ℤ) n|) atTop atTop := by
  by_contra h_contra;
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℚ, c₀ ≠ 0 ∧ F.coeff (order F) = c₀ := by
    exact ⟨ F.coeff ( order F ), by intro h; exact absurd ( HahnSeries.coeff_order_eq_zero.mp h ) ( by aesop ), rfl ⟩;
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, |pval (F - HahnSeries.single (order F) c₀) K n| ≤ C * (n : ℝ) ^ (-(order F) - 1) := by
    have hG_order : (F - HahnSeries.single (order F) c₀).order ≥ order F + 1 := by
      have hG_order : ∀ k : ℤ, k ≤ order F → (F - HahnSeries.single (order F) c₀).coeff k = 0 := by
        intro k hk; by_cases hk' : k = order F <;> simp_all +decide ;
        grind +suggestions;
      by_cases h : F - HahnSeries.single ( order F ) c₀ = 0 <;> simp_all +decide [ HahnSeries.le_order_iff_forall ];
    have := pval_bigOpow ( F - HahnSeries.single ( order F ) c₀ ) K;
    exact BigOpow.mono this ( by linarith );
  -- Using the triangle inequality, we have $|pval F K n| \geq |c₀| * n^{-order F} - C * n^{-order F - 1}$.
  have h_triangle : ∀ᶠ n in atTop, |pval F K n| ≥ |(c₀ : ℝ)| * (n : ℝ) ^ (-(order F)) - C * (n : ℝ) ^ (-(order F) - 1) := by
    filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn';
    have h_triangle : pval F K n = (c₀ : ℝ) * (n : ℝ) ^ (-(order F)) + pval (F - HahnSeries.single (order F) c₀) K n := by
      rw [ ← pval_single_eq _ _ _ _ ( by linarith ), ← pval_add ];
      rw [ add_sub_cancel ];
    cases abs_cases ( pval F K n ) <;> cases abs_cases ( c₀ : ℝ ) <;> nlinarith [ abs_le.mp hn, show ( n : ℝ ) ^ ( -order F ) > 0 by positivity ];
  -- Factor out $n^{-order F - 1}$ from the right-hand side of the inequality.
  have h_factor : ∀ᶠ n in atTop, |pval F K n| ≥ (n : ℝ) ^ (-(order F) - 1) * (|(c₀ : ℝ)| * (n : ℝ) - C) := by
    filter_upwards [ h_triangle, Filter.eventually_gt_atTop 0 ] with n hn hn' ; convert hn using 1 ; ring;
    rw [ show ( -order F : ℤ ) = -1 - order F + 1 by ring, zpow_add₀ ( by positivity ), zpow_one ] ; ring;
  -- Since $|c₀| > 0$ and $n \to \infty$, we have $|c₀| * n - C \to \infty$.
  have h_lim : Filter.Tendsto (fun n : ℕ => |(c₀ : ℝ)| * (n : ℝ) - C) Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_add_const_right _ _ ( tendsto_natCast_atTop_atTop.const_mul_atTop ( abs_pos.mpr ( by simpa using hc₀.1 ) ) );
  refine' h_contra _;
  refine' Filter.tendsto_atTop_mono' _ _ _;
  use fun n => |(c₀ : ℝ)| * (n : ℝ) - C;
  · filter_upwards [ h_factor, h_lim.eventually_gt_atTop 0, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' using le_trans ( le_mul_of_one_le_left ( by linarith ) ( one_le_zpow₀ ( by norm_cast ) ( by linarith ) ) ) hn;
  · convert h_lim using 1

/-! ## Positive degree ⇒ negative order of the arithmetic formal partial quotient -/

/-- If the `J`-th arithmetic formal partial quotient has positive degree (`0 < edeg L J`),
then the arithmetic floor of the `J`-th iterate has negative `t`-adic order. -/
theorem afloorG_iterate_order_neg (L : ℚ⸨X⸩) (J : ℕ) (h : 0 < edeg L J) :
    (afloorG (agaussG^[J] L)).order < 0 := by
  have hlt : (agaussG^[J] L).order < 0 := edeg_pos_iff.mp h
  rw [afloorG_order_of_order_neg hlt]
  exact hlt

/-! ## An infinite set of naturals is frequently large -/

/-- An infinite set of naturals meets every up-set: it is `Frequently` at `atTop`. -/
theorem frequently_atTop_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ᶠ n in atTop, n ∈ S := by
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨b, hb, hab⟩ := hS.exists_gt a
  exact ⟨b, hab.le, hb⟩

/-! ## Theorem 7.1 (Collective unboundedness) -/

/-- **Theorem 7.1 = Theorem 1.4 (Collective unboundedness).**

Let `L ∈ ℚ((t))` be the (constant) governing series of a real sequence `a` — in the paper,
`L = (1+t)^α` and `aₙ = ((n+1)/n)^α`.  Assume `L` is irrational (`hL`), and assume the
formal-stability conclusion of Theorem 3.6(i) (`hstab`): at each depth `J`, the real partial
quotients `realPQ J (a n)` eventually equal the arithmetic formal partial-quotient values
`pval (afloorG (agaussG^[J] L)) K n`.

Then for **any** infinite set `S ⊆ ℕ` (the paper's `{nᵢ} ⊂ ℤ⁺`) there are **infinitely many
depths `J`** at which the real partial quotients `{PQ_J(a n) : n ∈ S}` are unbounded (take
`M` arbitrarily large; some `n ∈ S` exceeds it). -/
theorem theorem_7_1 (L : ℚ⸨X⸩) (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (K : ℕ)
    (hstab : ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
        realPQ J (a n) = pval (afloorG (agaussG^[J] L)) (K : ℤ) n)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  -- It suffices to show the (infinite) set of positive-degree depths is contained in it.
  apply Set.Infinite.mono (s := {J : ℕ | 0 < edeg L J})
  · -- Membership: at a positive-degree depth `J`, `PQ_J` is unbounded on `S`.
    intro J (hJ : 0 < edeg L J) M
    -- The arithmetic formal partial quotient has negative order, so its values blow up.
    have hord : (afloorG (agaussG^[J] L)).order < 0 := afloorG_iterate_order_neg L J hJ
    have hK : (afloorG (agaussG^[J] L)).order ≤ (K : ℤ) := le_trans hord.le (by positivity)
    have hT : Tendsto (fun n : ℕ => |pval (afloorG (agaussG^[J] L)) (K : ℤ) n|) atTop atTop :=
      pval_abs_tendsto_atTop_of_order_neg _ _ hord hK
    -- Transport along the eventual identity `realPQ = pval` (Theorem 3.6(i)).
    have hT' : Tendsto (fun n : ℕ => |realPQ J (a n)|) atTop atTop := by
      apply hT.congr'
      filter_upwards [hstab J] with n hn using by rw [hn]
    -- Large values of `|PQ_J|` occur at arbitrarily large `n`, hence at some `n ∈ S`.
    have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ J (a n)| := hT'.eventually (eventually_gt_atTop M)
    obtain ⟨n, hnS, hMn⟩ :=
      ((frequently_atTop_of_infinite hS).and_eventually hev).exists
    exact ⟨n, hnS, hMn⟩
  · -- Infinitely many positive-degree depths: this is Lemma 5.2 (`edeg_infinitely_pos`).
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨j, hj, hjpos⟩ := edeg_infinitely_pos hL (B + 1)
    have := hB (show j ∈ {J : ℕ | 0 < edeg L J} from hjpos)
    omega

end QPCF