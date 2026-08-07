import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.Convergents
import RequestProject.QPCF.DegreeDecrease
import RequestProject.QPCF.GoverningFamily

/-!
# Analytic foundation for the converse (corrected Proposition 3.7)

Reusable, `CorrectedDef32`-independent lemmas needed to turn the exact continued-fraction
error identity into asymptotic (Poincaré) governance:

* `poly_eval_abs_lower` / `poly_eval_isBigOpow` — polynomial growth two-sided bounds:
  `|Q.eval n| ≍ n^{deg Q}`.
* `ratSeq_governs` — a rational sequence `n ↦ P(n)/Q(n)` is governed (Definition 3.1) by
  its expansion-at-infinity Laurent series, and that series has a controlled order.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators LaurentSeries

/-
Upper polynomial growth: `n ↦ Q.eval n` is `O(n^{deg Q})`.
-/
theorem poly_eval_isBigOpow (Q : Polynomial ℚ) :
    BigOpow (fun n : ℕ => ((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (Q.natDegree) := by
  refine' ⟨ ∑ i ∈ Finset.range ( Q.natDegree + 1 ), |Q.coeff i|, _ ⟩;
  simp +decide [ Polynomial.eval_eq_sum_range ];
  refine' ⟨ 1, fun n hn => _ ⟩ ; rw [ Finset.sum_mul _ _ _ ] ; refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _ ; refine' Finset.sum_le_sum fun i hi => _ ; simp +decide [ abs_mul ] ; gcongr ; norm_cast ; linarith [ Finset.mem_range.mp hi ] ;

/-
Lower polynomial growth: eventually `|Q.eval n| ≥ c · n^{deg Q}` for some `c > 0`
(for nonzero `Q`).
-/
theorem poly_eval_abs_lower (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (Q.natDegree) ≤ |((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ)| := by
  have h_eval_leading_coeff : Filter.Tendsto (fun n : ℕ => |(Q.eval ((n : ℕ) : ℚ) : ℚ)| / ((n : ℕ) : ℚ) ^ Q.natDegree) Filter.atTop (nhds (|Q.leadingCoeff|)) := by
    have h_leading_coeff : Filter.Tendsto (fun n : ℕ => (Q.eval (n : ℚ)) / (n : ℚ) ^ Q.natDegree) Filter.atTop (nhds (Q.leadingCoeff)) := by
      have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq Q;
      convert this ( Polynomial.X ^ Q.natDegree ) _ |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop using 2 <;> norm_num [ Polynomial.degree_eq_natDegree hQ ];
    convert h_leading_coeff.abs using 2 ; norm_num [ abs_div, abs_mul ];
  have h_pos : ∃ N : ℕ, ∀ n ≥ N, |(Q.eval ((n : ℕ) : ℚ) : ℚ)| / ((n : ℕ) : ℚ) ^ Q.natDegree ≥ |Q.leadingCoeff| / 2 := by
    exact Filter.eventually_atTop.mp ( h_eval_leading_coeff.eventually ( le_mem_nhds <| half_lt_self <| abs_pos.mpr <| Polynomial.leadingCoeff_ne_zero.mpr hQ ) );
  obtain ⟨ N, hN ⟩ := h_pos;
  refine' ⟨ |Q.leadingCoeff| / 2, _, _ ⟩;
  · exact div_pos ( mod_cast abs_pos.mpr ( Polynomial.leadingCoeff_ne_zero.mpr hQ ) ) zero_lt_two;
  · filter_upwards [ Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0 ] with n hn hn' ; specialize hN n hn ; rw [ ge_iff_le, le_div_iff₀ ] at hN <;> norm_cast at * ; aesop

/-- The expansion-at-infinity Laurent series of a polynomial: `∑ᵢ P.coeff i · X^{-i}`
(with `X ↔ n⁻¹`). -/
noncomputable def polyExpansion (P : Polynomial ℚ) : ℚ⸨X⸩ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), HahnSeries.single (-(i : ℤ)) (P.coeff i)

/-
The coefficient of `polyExpansion P` at exponent `k` is `P.coeff (-k).toNat` when
`k ≤ 0` (and `-k ≤ deg`), and `0` when `k > 0`.
-/
theorem polyExpansion_coeff (P : Polynomial ℚ) (i : ℕ) :
    (polyExpansion P).coeff (-(i : ℤ)) = P.coeff i := by
  unfold polyExpansion;
  by_cases hi : i ≤ P.natDegree <;> simp_all +decide [ HahnSeries.coeff_sum, HahnSeries.coeff_single ];
  rw [ Polynomial.coeff_eq_zero_of_natDegree_lt hi ]

theorem polyExpansion_coeff_pos (P : Polynomial ℚ) {k : ℤ} (hk : 0 < k) :
    (polyExpansion P).coeff k = 0 := by
  -- By definition of `polyExpansion`, we know that its coefficient at `k` is zero for `k > 0`.
  have h_polyExpansion_def : polyExpansion P = ∑ i ∈ Finset.range (P.natDegree + 1), HahnSeries.single (-(i : ℤ)) (P.coeff i) := by
    rfl;
  rw [ h_polyExpansion_def, HahnSeries.coeff_sum ];
  exact Finset.sum_eq_zero fun i hi => by rw [ HahnSeries.coeff_single ] ; split_ifs <;> norm_num ; linarith;

theorem polyExpansion_coeff_lt (P : Polynomial ℚ) {k : ℤ} (hk : k < -(P.natDegree : ℤ)) :
    (polyExpansion P).coeff k = 0 := by
  have h_coeff_zero : ∀ i ∈ Finset.range (P.natDegree + 1), (HahnSeries.single (-(i : ℤ)) (P.coeff i)).coeff k = 0 := by
    grind +suggestions;
  convert Finset.sum_eq_zero h_coeff_zero;
  convert HahnSeries.coeff_sum _

/-
A single monomial sequence `n ↦ c · n^i` is governed by `single (-i) c`.
-/
theorem monomial_governs (i : ℕ) (c : ℚ) :
    Governs (HahnSeries.single (-(i : ℤ)) c) (fun n : ℕ => (c : ℝ) * (n : ℝ) ^ i) := by
  intro N;
  by_cases h : - ( i : ℤ ) ≤ N <;> simp_all +decide [ pval_eq_finset_sum ];
  · refine' ⟨ 0, _ ⟩ ; norm_num;
    by_cases hc : c = 0 <;> simp_all +decide [ HahnSeries.order ];
    refine' ⟨ 1, fun n hn => _ ⟩ ; erw [ Finset.sum_eq_single ( -i : ℤ ) ] <;> simp_all +decide [ HahnSeries.coeff_single ];
  · rw [ Finset.Icc_eq_empty ] <;> norm_num;
    · convert poly_eval_isBigOpow ( Polynomial.C c * Polynomial.X ^ i ) |> fun h => h.mono _ using 1;
      · norm_num;
      · by_cases hc : c = 0 <;> simp_all +decide [ Polynomial.natDegree_C_mul_X_pow ] ; linarith;
        grind;
    · by_cases hc : c = 0 <;> simp_all +decide [ HahnSeries.order ];
      linarith

/-
**Polynomial sequences are governed** by their expansion-at-infinity series.
-/
theorem polyExpansion_governs (P : Polynomial ℚ) :
    Governs (polyExpansion P) (fun n : ℕ => ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) := by
  have h_expansion : polyExpansion P = ∑ i ∈ Finset.range (P.natDegree + 1), HahnSeries.single (-(i : ℤ)) (P.coeff i) := by
    rfl;
  convert Governs.add ( governs_zero_iff.mpr _ ) _ using 1;
  rw [ h_expansion, zero_add ];
  rotate_left;
  exact fun n => ∑ i ∈ Finset.range ( P.natDegree + 1 ), ( P.coeff i : ℝ ) * ( n : ℝ ) ^ i;
  exact fun _ => 0;
  · exact fun _ => tendsto_const_nhds.congr fun _ => by norm_num;
  · induction' ( Finset.range ( P.natDegree + 1 ) ) using Finset.induction <;> simp_all +decide [ Finset.sum_range_succ ];
    · exact Governs.zero;
    · exact Governs.add ( monomial_governs _ _ ) ‹_›;
  · norm_num [ Polynomial.eval_eq_sum_range ]

theorem polyExpansion_ne_zero (P : Polynomial ℚ) (hP : P ≠ 0) : polyExpansion P ≠ 0 := by
  contrapose! hP; have := polyExpansion_coeff P ( P.natDegree ) ; simp_all +decide [ Polynomial.leadingCoeff_eq_zero ] ;
  -- If the leading coefficient of P is zero, then P must be the zero polynomial.
  apply Polynomial.leadingCoeff_eq_zero.mp this.symm

theorem polyExpansion_order (P : Polynomial ℚ) (hP : P ≠ 0) :
    (polyExpansion P).order = -(P.natDegree : ℤ) := by
  refine' le_antisymm _ _;
  · refine' HahnSeries.order_le_of_coeff_ne_zero _;
    rw [ polyExpansion_coeff ] ; aesop;
  · refine' le_of_not_gt fun h => _;
    have := HahnSeries.coeff_order_ne_zero ( polyExpansion_ne_zero P hP );
    exact this ( polyExpansion_coeff_lt P <| by linarith )

/-- **Polynomial sequences are governed.**  `n ↦ P(n)` is governed by a Laurent series
`g` supported in non-positive powers of `X` (`X ↔ n⁻¹`), namely `g = ∑ᵢ P.coeff i · X^{-i}`,
with `g.order = -(deg P)` and `g ≠ 0` when `P ≠ 0`. -/
theorem poly_governs (P : Polynomial ℚ) :
    ∃ g : ℚ⸨X⸩,
      Governs g (fun n : ℕ => ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
        ∧ (P ≠ 0 → g ≠ 0 ∧ g.order = -(P.natDegree : ℤ)) :=
  ⟨polyExpansion P, polyExpansion_governs P,
    fun hP => ⟨polyExpansion_ne_zero P hP, polyExpansion_order P hP⟩⟩

/-
If `a` is governed by a nonzero `f`, then `|a n|` is eventually bounded below by
`c · n^{-f.order}` for some `c > 0`; in particular `a n ≠ 0` eventually.
-/
theorem Governs.abs_lower {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) (hf0 : f ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-f.order) ≤ |a n| := by
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, |pval f f.order n| ≥ c * (n : ℝ) ^ (-f.order) := by
    have h_pval_abs_lower : ∀ᶠ n : ℕ in atTop, |pval f f.order n| = |(f.coeff f.order : ℝ)| * (n : ℝ) ^ (-f.order) := by
      refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ; rw [ pval_eq_finset_sum ] ; simp +decide [ hn ] ;
    exact ⟨ |f.coeff f.order|, abs_pos.mpr ( by simpa using HahnSeries.coeff_order_ne_zero hf0 ), h_pval_abs_lower.mono fun n hn => hn.ge ⟩;
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |a n - pval f f.order n| ≤ C * (n : ℝ) ^ (-(f.order + 1)) := by
    exact hf _;
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, C * (n : ℝ) ^ (-(f.order + 1)) ≤ (c / 2) * (n : ℝ) ^ (-f.order) := by
    suffices h_div : ∃ N : ℕ, ∀ n ≥ N, C * (n : ℝ) ^ (-1 : ℤ) ≤ c / 2 by
      obtain ⟨ N, hN ⟩ := h_div; use N + 1; intros n hn; convert mul_le_mul_of_nonneg_right ( hN n ( by linarith ) ) ( show ( 0 : ℝ ) ≤ ( n : ℝ ) ^ ( -f.order : ℤ ) by positivity ) using 1 ; ring;
      rw [ mul_assoc, ← zpow_add₀ ( by norm_cast; linarith ) ] ; ring;
    norm_num [ zpow_neg_one ];
    exact ⟨ ⌈C / ( c / 2 ) ⌉₊ + 1, fun n hn => by rw [ ← div_eq_mul_inv ] ; rw [ div_le_iff₀ ] <;> nlinarith [ Nat.le_ceil ( C / ( c / 2 ) ), show ( n : ℝ ) ≥ ⌈C / ( c / 2 ) ⌉₊ + 1 by exact_mod_cast hn, mul_div_cancel₀ C ( by positivity : ( c / 2 ) ≠ 0 ) ] ⟩;
  refine' ⟨ c / 2, half_pos hc_pos, _ ⟩;
  filter_upwards [ hc, hC, Filter.eventually_ge_atTop N ] with n hn hn' hn'' using by cases abs_cases ( a n ) <;> cases abs_cases ( pval f ( HahnSeries.order f ) n ) <;> linarith [ abs_le.mp hn', hN n hn'' ] ;

/-
Negligibility is preserved under eventual equality.
-/
theorem Negligible.congr_ev {a b : ℕ → ℝ} (ha : Negligible a) (h : a =ᶠ[atTop] b) :
    Negligible b := by
  intro k;
  convert ha k |> Filter.Tendsto.congr' _ using 2;
  filter_upwards [ h ] with n hn using by rw [ hn ] ;

/-
If `a` is governed by a nonzero `f`, then `a n ≠ 0` eventually.
-/
theorem Governs.eventually_ne_zero {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) (hf0 : f ≠ 0) :
    ∀ᶠ n : ℕ in atTop, a n ≠ 0 := by
  have := Governs.abs_lower hf hf0;
  obtain ⟨ c, hc₀, hc ⟩ := this; filter_upwards [ hc, Filter.eventually_gt_atTop 0 ] with n hn hn'; contrapose! hn; simp_all +decide [ ne_of_gt ] ;
  positivity

/-
If `a` is governed by a nonzero `f`, its reciprocal is polynomially bounded.
-/
theorem Governs.polyBounded_inv {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) (hf0 : f ≠ 0) :
    PolyBounded (fun n : ℕ => (a n)⁻¹) := by
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-f.order) ≤ |a n| := Governs.abs_lower hf hf0;
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ (-f.order) ≤ |a n| := by
    aesop;
  -- Take `C = c⁻¹` and `d = f.order.toNat`.
  use c⁻¹, f.order.toNat;
  filter_upwards [ Filter.eventually_ge_atTop N₀, Filter.eventually_gt_atTop 0 ] with n hn hn';
  rw [ abs_inv, inv_le_comm₀ ] <;> try positivity;
  · refine le_trans ?_ ( hN₀ n hn );
    rcases k : HahnSeries.order f with ( _ | k ) <;> simp_all +decide [ zpow_neg, zpow_ofNat ];
    · linarith;
    · exact_mod_cast Nat.one_le_pow _ _ hn';
  · exact lt_of_lt_of_le ( mul_pos hc_pos ( by positivity ) ) ( hN₀ n hn )

/-- **Inverse governance.**  If `a` is governed by a nonzero series `f`, then the
reciprocal `n ↦ (a n)⁻¹` is governed by `f⁻¹`. -/
theorem Governs.inv {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) (hf0 : f ≠ 0) :
    Governs f⁻¹ (fun n : ℕ => (a n)⁻¹) := by
  obtain ⟨b, hb⟩ := Governs.exists f⁻¹
  -- a * b is asymptotically 1
  have hmul : Governs (1 : ℚ⸨X⸩) (fun n => a n * b n) := by
    have := Governs.mul hf hb
    rwa [mul_inv_cancel₀ hf0] at this
  have hae1 : AsymEquiv (fun n => a n * b n) (fun _ => (1 : ℝ)) :=
    Governs.asymEquiv_of_eq hmul Governs.one
  -- b ∼ 1/a
  have hne : ∀ᶠ n : ℕ in atTop, a n ≠ 0 := Governs.eventually_ne_zero hf hf0
  have hpb : PolyBounded (fun n : ℕ => (a n)⁻¹) := Governs.polyBounded_inv hf hf0
  have hneg : Negligible (fun n => (a n * b n - 1) * (a n)⁻¹) :=
    Negligible.mul_polyBounded hae1 hpb
  have hae2 : AsymEquiv b (fun n => (a n)⁻¹) := by
    refine hneg.congr_ev ?_
    filter_upwards [hne] with n hn
    field_simp
  exact Governs.congr hb hae2

/-- **Rational sequences are governed.**  The real sequence `n ↦ P(n)/Q(n)` (for `Q ≠ 0`)
is governed, in the sense of Definition 3.1, by a Laurent series `g ∈ ℚ⸨X⸩` (its
asymptotic expansion in powers of `n⁻¹` at `n → ∞`), whose order is
`deg Q − deg P`. -/
theorem ratSeq_governs (P Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ g : ℚ⸨X⸩,
      Governs g (fun n : ℕ => ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
        ∧ (P ≠ 0 → g ≠ 0 ∧ g.order = (Q.natDegree : ℤ) - (P.natDegree : ℤ)) := by
  obtain ⟨gP, hgP, hgP'⟩ := poly_governs P
  obtain ⟨gQ, hgQ, hgQ'⟩ := poly_governs Q
  have hgQ0 : gQ ≠ 0 := (hgQ' hQ).1
  refine ⟨gP * gQ⁻¹, ?_, ?_⟩
  · have := Governs.mul hgP (Governs.inv hgQ hgQ0)
    simpa only [div_eq_mul_inv] using this
  · intro hP
    have hgP0 : gP ≠ 0 := (hgP' hP).1
    refine ⟨mul_ne_zero hgP0 (inv_ne_zero hgQ0), ?_⟩
    rw [HahnSeries.order_mul hgP0 (inv_ne_zero hgQ0), order_laurent_inv gQ hgQ0,
      (hgP' hP).2, (hgQ' hQ).2]
    ring

/-- Explicit-witness form of `ratSeq_governs`: the canonical expansion-at-infinity series
`polyExpansion P * (polyExpansion Q)⁻¹` governs `n ↦ P(n)/Q(n)`. -/
theorem ratSeq_governs_expansion (P Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    Governs (polyExpansion P * (polyExpansion Q)⁻¹)
      (fun n : ℕ => ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) := by
  have := Governs.mul (polyExpansion_governs P)
    (Governs.inv (polyExpansion_governs Q) (polyExpansion_ne_zero Q hQ))
  simpa only [div_eq_mul_inv] using this

end QPCF