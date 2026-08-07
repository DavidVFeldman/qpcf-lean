import Mathlib
import RequestProject.Continuants
import RequestProject.PolyCont
import RequestProject.Setup
import RequestProject.RealBound
import RequestProject.Laurent

/-!
# The analytic tail (Lemma 6.5)

We prove the analytic tail lemma by the method of the document: factor a power of `t`
out of the rational function and evaluate; no radius-of-convergence machinery.

Concretely, for `R = U(1/t)/V(1/t)` with truncation `S` (degrees `≤ N`), the
polynomial `B := X^{N+s} U - X^s (V·A)` (with `A` the polynomial encoding of the
truncation and `s` a nonnegative shift making all exponents nonnegative) satisfies
`ι(B) = t^{-(N+s)} ι(V) (R - S)`, whose valuation is `≤ exp(deg V + s - 1)`; hence
`deg B ≤ deg V + s - 1`.  The real value `U(n)/V(n)` minus the truncation equals
`B(n)/(n^{N+s} V(n))`, which is `O(n^{-N-1})`.
-/

namespace ConverseGov

open scoped Classical
open HahnSeries Polynomial Filter Asymptotics

set_option maxHeartbeats 1000000

variable (U V : Polynomial ℚ)

/-- `R = U(1/t)/V(1/t) ∈ ℚ⸨X⸩`. -/
noncomputable def Rser : LaurentSeries ℚ := iota U / iota V

/-- The nonnegative shift `s = max(0,-N)`, making `N + s ≥ 0`. -/
def shift (N : ℤ) : ℕ := (-N).toNat

/-- The Laurent-polynomial truncation `S = ∑_{k=ord R}^N (R.coeff k) t^k`. -/
noncomputable def Sser (N : ℤ) : LaurentSeries ℚ :=
  ∑ k ∈ Finset.Icc (Rser U V).order N, HahnSeries.single k ((Rser U V).coeff k)

/-- The polynomial `A = ∑_{k=ord R}^N (R.coeff k) X^{N-k}` (so `A(n) = n^N · trunc(n)`). -/
noncomputable def Apoly (N : ℤ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc (Rser U V).order N, Polynomial.monomial (N - k).toNat ((Rser U V).coeff k)

/-- `B = X^{N+s} U - X^s (V·A)`. -/
noncomputable def Bpoly (N : ℤ) : Polynomial ℚ :=
  Polynomial.X ^ (N + shift N).toNat * U -
    Polynomial.X ^ shift N * (V * Apoly U V N)

variable {U V}

/-
`v(single a 1) = exp(-a)`.
-/
lemma v_single_one (a : ℤ) :
    Valued.v (HahnSeries.single a (1 : ℚ) : LaurentSeries ℚ) = WithZero.exp (-a) := by
  rw [ v_eq_exp_neg_order ];
  · rw [ HahnSeries.order_single ] ; norm_num;
  · aesop

/-
The truncation `S` matches `R` in every degree `≤ N`.
-/
lemma RmS_coeff_zero (N : ℤ) : ∀ k : ℤ, k ≤ N → (Rser U V - Sser U V N).coeff k = 0 := by
  intro k hk; by_cases h : ( Rser U V ).order ≤ k <;> simp_all +decide [ Finset.sum_ite_eq, HahnSeries.coeff_sub ] ;
  · unfold Sser; simp +decide [ Finset.sum_ite_eq', HahnSeries.coeff_single, h, hk ] ;
    rw [ Finset.sum_eq_single k ] <;> aesop;
  · rw [ HahnSeries.coeff_eq_zero_of_lt_order ];
    · unfold Sser;
      simp +decide [ HahnSeries.coeff_sum, HahnSeries.coeff_single ];
      exact Finset.sum_eq_zero fun x hx => if_neg <| ne_of_lt <| lt_of_lt_of_le h <| Finset.mem_Icc.mp hx |>.1;
    · exact h

/-- Hence `v(R - S) ≤ exp(-(N+1))`. -/
lemma v_RmS (N : ℤ) : Valued.v (Rser U V - Sser U V N) ≤ WithZero.exp (-(N + 1)) := by
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro k hk
  exact RmS_coeff_zero N k (by omega)

/-
`ι(A) = t^{-N} · S`.
-/
lemma iota_Apoly (N : ℤ) :
    iota (Apoly U V N) = HahnSeries.single (-N) 1 * Sser U V N := by
  unfold Apoly Sser;
  simp +decide [ iota_monomial, Finset.mul_sum ];
  exact Finset.sum_congr rfl fun x hx => by rw [ max_eq_left ( by linarith [ Finset.mem_Icc.mp hx ] ) ] ; ring;

/-- `ι(U) = ι(V) · R`. -/
lemma iota_U_eq (hV : V ≠ 0) : iota U = iota V * Rser U V := by
  rw [Rser, mul_div_cancel₀]
  exact iota_ne_zero hV

/-
`ι(B) = t^{-(N+s)} · ι(V) · (R - S)`.
-/
lemma iota_Bpoly (hV : V ≠ 0) (N : ℤ) :
    iota (Bpoly U V N) =
      HahnSeries.single (-(N + (shift N : ℤ))) 1 * (iota V * (Rser U V - Sser U V N)) := by
  unfold Bpoly;
  simp +decide [ mul_sub, ← mul_assoc ];
  rw [ show iota X = HahnSeries.single ( -1 ) 1 from ?_ ];
  · rw [ iota_U_eq hV, iota_Apoly ];
    congr 1;
    · rw [ show ( single ( -1 ) 1 : LaurentSeries ℚ ) ^ ( Int.toNat ( N + shift N ) ) = single ( - ( Int.toNat ( N + shift N ) : ℤ ) ) 1 from ?_ ];
      · grind +locals;
      · induction' ( N + shift N |> Int.toNat ) with n ih <;> simp_all +decide [ pow_succ, HahnSeries.single_mul_single ];
        ring;
    · simp +decide [ mul_assoc, mul_left_comm, ← mul_assoc, ← single_pow ];
      simp +decide [ add_comm, single_mul_single ];
  · exact Polynomial.aeval_X _

/-
The valuation bound `v(ι B) ≤ exp(deg V + s - 1)`.
-/
lemma v_Bpoly (hV : V ≠ 0) (N : ℤ) :
    Valued.v (iota (Bpoly U V N)) ≤ WithZero.exp ((V.natDegree : ℤ) + (shift N : ℤ) - 1) := by
  rw [ iota_Bpoly ];
  · rw [ map_mul, map_mul ];
    convert mul_le_mul' le_rfl ( mul_le_mul' le_rfl ( v_RmS N ) ) using 1;
    rw [ v_single_one, v_iota ];
    · rw [ ← WithZero.exp_add, ← WithZero.exp_add ] ; ring;
    · assumption;
  · assumption

/-
`B` has degree `< deg V + s`: its coefficients vanish from `deg V + s` on.
-/
lemma Bpoly_coeff_zero (hV : V ≠ 0) (N : ℤ) :
    ∀ i : ℕ, V.natDegree + shift N ≤ i → (Bpoly U V N).coeff i = 0 := by
  intro i hi;
  -- By definition of `shift`, we know that `-(i : ℤ) < 1 - ((V.natDegree : ℤ) + shift N)`.
  have h_neg_i_lt : -(i : ℤ) < 1 - ((V.natDegree : ℤ) + shift N) := by
    linarith;
  have h_coeff_zero : ∀ j : ℤ, j < 1 - ((V.natDegree : ℤ) + shift N) → (iota (Bpoly U V N)).coeff j = 0 := by
    have h_coeff_zero : Valued.v (iota (Bpoly U V N)) ≤ WithZero.exp (-(1 - ((V.natDegree : ℤ) + shift N))) := by
      convert v_Bpoly hV N using 1 ; ring;
    have := @LaurentSeries.valuation_le_iff_coeff_lt_eq_zero;
    exact this _ |>.1 h_coeff_zero;
  rw [ ← iota_coeff_neg, h_coeff_zero _ h_neg_i_lt ]

/-
Real evaluation of a polynomial whose high coefficients vanish is `O(n^{M-1})`.
-/
lemma pev_isBigO_of_coeff_zero (W : Polynomial ℚ) (M : ℕ)
    (h : ∀ i : ℕ, M ≤ i → W.coeff i = 0) :
    (fun n : ℕ => pev W n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((M : ℤ) - 1)) := by
  by_cases hM : M = 0;
  · rw [ show W = 0 from Polynomial.ext fun n => by aesop ] ; norm_num [ pev ] ;
    exact Asymptotics.isBigO_zero _ _;
  · -- For $n \geq 1$, we have $|pev W n| \leq \sum_{i=0}^{M-1} |W.coeff i| \cdot n^i$.
    have h_bound : ∀ n : ℕ, 1 ≤ n → |pev W n| ≤ ∑ i ∈ Finset.range M, |(W.coeff i : ℝ)| * (n : ℝ) ^ i := by
      intro n hn
      have h_eval : pev W n = ∑ i ∈ Finset.range M, (W.coeff i : ℝ) * (n : ℝ) ^ i := by
        unfold pev; rw [ Polynomial.eval_eq_sum_range' ] ; norm_cast;
        contrapose! h;
        exact ⟨ W.natDegree, h, by aesop ⟩;
      exact h_eval ▸ le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ n ^ i ) ] );
    -- Since $n^i \leq n^{M-1}$ for all $i \leq M-1$ and $n \geq 1$, we can bound the sum.
    have h_sum_bound : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range M, |(W.coeff i : ℝ)| * (n : ℝ) ^ i ≤ (∑ i ∈ Finset.range M, |(W.coeff i : ℝ)|) * (n : ℝ) ^ (M - 1) := by
      exact fun n hn => by rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ( pow_le_pow_right₀ ( mod_cast hn ) ( Nat.le_pred_of_lt ( Finset.mem_range.mp hi ) ) ) ( abs_nonneg _ ) ;
    refine' Asymptotics.IsBigO.of_bound ( ∑ i ∈ Finset.range M, |↑ ( W.coeff i )| ) _;
    filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using le_trans ( h_bound n hn ) ( le_trans ( h_sum_bound n hn ) ( by cases M <;> aesop ) )

/-
The real identity `U(n)/V(n) - trunc(n) = B(n)/(n^{N+s} V(n))`.
-/
lemma real_identity (N : ℤ) {n : ℕ} (hn : 1 ≤ n) (hV : pev V n ≠ 0) :
    pev U n / pev V n -
        (∑ k ∈ Finset.Icc (Rser U V).order N, (((Rser U V).coeff k : ℚ) : ℝ) * (n : ℝ) ^ (-k)) =
      pev (Bpoly U V N) n / ((n : ℝ) ^ (N + (shift N : ℤ)) * pev V n) := by
  convert congr_arg ( fun x : ℝ => x / ( n ^ ( N + shift N ) * pev V n ) ) ?_ using 1;
  rotate_left;
  exact ( n : ℝ ) ^ ( N + shift N ) * pev U n - ( n : ℝ ) ^ ( shift N ) * ( pev V n * ∑ k ∈ Finset.Icc ( order ( Rser U V ) ) N, ( Rser U V |> HahnSeries.coeff ) k * ( n : ℝ ) ^ ( N - k ) );
  · unfold Bpoly; simp +decide [ pev ] ;
    unfold Apoly; simp +decide [ Polynomial.eval_finset_sum ] ;
    rw [ ← Int.toNat_of_nonneg ( show 0 ≤ N + ↑ ( shift N ) from _ ) ];
    · congr! 3;
      refine' Finset.sum_congr rfl fun x hx => _;
      rw [ ← zpow_natCast, Int.toNat_of_nonneg ( sub_nonneg.mpr <| Finset.mem_Icc.mp hx |>.2 ) ];
    · unfold shift; omega;
  · rw [ eq_div_iff ];
    · norm_num [ zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ), zpow_sub₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] ; ring;
      simp +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, hV ];
    · exact mul_ne_zero ( by positivity ) hV

/-
**Lemma 6.5 (Analytic tail), core form.**
-/
lemma tail_core (hV : 0 < V.leadingCoeff) (N : ℤ) :
    (fun n : ℕ => pev U n / pev V n -
        (∑ k ∈ Finset.Icc (Rser U V).order N, (((Rser U V).coeff k : ℚ) : ℝ) * (n : ℝ) ^ (-k)))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(N + 1))) := by
  -- Let hV0 : V ≠ 0 (from 0 < V.leadingCoeff). Obtain c > 0 with hc : ∀ᶠ n, c*(n:ℝ)^V.natDegree ≤ pev V n from pev_lower_bound V hV.
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ V.natDegree ≤ pev V n := by
    convert pev_lower_bound V hV using 1;
  have h_den : (fun n : ℕ => ((n : ℝ) ^ (N + (shift N : ℤ)) * pev V n)⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-((N + (shift N : ℤ)) + (V.natDegree : ℤ)))) := by
    refine' Asymptotics.isBigO_iff.mpr _;
    refine' ⟨ 1 / c, _ ⟩ ; filter_upwards [ hc, Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide;
    rw [ abs_of_nonneg ( by exact le_trans ( by positivity ) hn ) ] ; rw [ ← mul_inv ] ; rw [ inv_le_comm₀ ] <;> norm_num [ zpow_add₀, zpow_neg, hn'.ne' ];
    · convert mul_le_mul_of_nonneg_right hn ( by positivity : 0 ≤ ( n : ℝ ) ^ N * ( n : ℝ ) ^ shift N ) using 1 ; ring;
    · exact mul_pos ( lt_of_lt_of_le ( by positivity ) hn ) ( by positivity );
    · positivity;
  have h_num : (fun n : ℕ => pev (Bpoly U V N) n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((V.natDegree + shift N : ℤ) - 1)) := by
    convert pev_isBigO_of_coeff_zero ( Bpoly U V N ) ( V.natDegree + shift N ) ( Bpoly_coeff_zero _ _ ) using 1;
    aesop;
  have h_prod : (fun n : ℕ => pev (Bpoly U V N) n * ((n : ℝ) ^ (N + (shift N : ℤ)) * pev V n)⁻¹) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(N + 1 : ℤ))) := by
    refine' h_num.mul h_den |> fun h => h.congr' _ _;
    · rfl;
    · filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn using by rw [ ← zpow_add₀ ( by positivity ) ] ; ring;
  refine' h_prod.congr' _ _;
  · filter_upwards [ hc, Filter.eventually_gt_atTop 0 ] with n hn hn';
    rw [ real_identity ];
    · ring;
    · linarith;
    · exact ne_of_gt ( lt_of_lt_of_le ( by positivity ) hn );
  · rfl

end ConverseGov