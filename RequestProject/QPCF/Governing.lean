import Mathlib
import RequestProject.QPCF.AsymEquiv

/-!
# Poincaré governance by a Laurent series (Section 3.1)

This file builds the analytic bridge underlying the main isomorphism theorem in the
*constant-family* case (the case where the governing family of Section 3.4 is constant on
`Ẑ`, i.e. governance by a single Laurent series — which already covers the paper's
headline examples `Rₙ`, `cos(1/n)`, `(1+t)^α`).

A real sequence `(aₙ)` is **governed** by a formal Laurent series `f ∈ Q((t))` if, for
every truncation order `N`, the difference between `aₙ` and the finite Poincaré sum
`∑_{k ≤ N} f_k n^{-k}` is `O(n^{-(N+1)})` (Definition 3.1).

The main results proved here (constant case):

* governance is closed under `+`, `*`, `neg` and contains `0`, `1`;
* the governing series is **unique** (`Governs.unique`);
* asymptotically equivalent sequences have the same governing series and conversely
  (`Governs.congr`, `Governs.asymEquiv_of_eq`);
* **every** Laurent series governs some sequence (`Governs.exists`, the realizability /
  surjectivity ingredient, via a Borel-type diagonal truncation).

These assemble in `RequestProject/QPCF/GoverningIso.lean` into a ring isomorphism
`S₁/∼ ≅ Q((t))`.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-- `BigOpow g e` means `g n = O(n^e)` as `n → ∞` (with `e : ℤ`). -/
def BigOpow (g : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |g n| ≤ C * (n : ℝ) ^ e

/-- The finite Poincaré partial sum `∑_{k ≤ N} f_k · n^{-k}` of a Laurent series `f`. -/
noncomputable def pval (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) : ℝ :=
  ∑ᶠ (k : ℤ) (_ : k ≤ N), (f.coeff k : ℝ) * (n : ℝ) ^ (-k)

/-- **Definition 3.1 (Poincaré governance).**  `(aₙ)` is governed by `f ∈ Q((t))` if for
every order `N`, `aₙ - ∑_{k ≤ N} f_k n^{-k} = O(n^{-(N+1)})`. -/
def Governs (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval f N n) (-(N + 1))

/-! ## `BigOpow` basics -/

theorem BigOpow.mono {g : ℕ → ℝ} {e e' : ℤ} (h : BigOpow g e) (hee : e ≤ e') :
    BigOpow g e' := by
  obtain ⟨ C, hC ⟩ := h;
  use Max.max C 1;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' using le_trans hn ( mul_le_mul ( le_max_left _ _ ) ( zpow_le_zpow_right₀ ( mod_cast hn' ) hee ) ( by positivity ) ( by positivity ) )

theorem BigOpow.add {g h : ℕ → ℝ} {e : ℤ} (hg : BigOpow g e) (hh : BigOpow h e) :
    BigOpow (fun n => g n + h n) e := by
  obtain ⟨ C₁, hC₁ ⟩ := hg; obtain ⟨ C₂, hC₂ ⟩ := hh; use C₁ + C₂; filter_upwards [ hC₁, hC₂ ] with n hn hn' using by rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp hn, abs_le.mp hn' ] ;

/-
Products of `BigOpow` sequences add exponents.
-/
theorem BigOpow.mul {g h : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hg : BigOpow g e₁) (hh : BigOpow h e₂) :
    BigOpow (fun n => g n * h n) (e₁ + e₂) := by
  obtain ⟨ C₁, hC₁ ⟩ := hg
  obtain ⟨ C₂, hC₂ ⟩ := hh
  use C₁ * C₂;
  filter_upwards [ hC₁, hC₂, Filter.eventually_gt_atTop 0 ] with n hn₁ hn₂ hn₃ using by rw [ abs_mul ] ; convert mul_le_mul hn₁ hn₂ ( by positivity ) ( by exact le_trans ( by positivity ) hn₁ ) using 1 ; rw [ zpow_add₀ ( by positivity ) ] ; ring;

/-
A `BigOpow g e` sequence is polynomially bounded.
-/
theorem BigOpow.polyBounded {g : ℕ → ℝ} {e : ℤ} (h : BigOpow g e) : PolyBounded g := by
  obtain ⟨ C, hC ⟩ := h;
  refine' ⟨ Max.max C 0, Int.toNat e, _ ⟩;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn';
  refine' le_trans hn ( mul_le_mul _ _ _ _ );
  · norm_num;
  · rcases e with ( _ | e ) <;> norm_num at *;
    exact inv_le_one_of_one_le₀ <| mod_cast Nat.one_le_pow _ _ hn';
  · positivity;
  · positivity

/-
`Negligible a` is exactly `O(n^{-k})` for all `k`.
-/
theorem negligible_iff_bigOpow {a : ℕ → ℝ} :
    Negligible a ↔ ∀ k : ℤ, BigOpow a (-k) := by
  constructor;
  · intro ha k;
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) ≥ k := by
      exact ⟨ Int.toNat k, Int.self_le_toNat k ⟩;
    have h_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |a n| ≤ C * (n : ℝ) ^ (-(m : ℤ)) := by
      obtain ⟨ C, hC ⟩ := Metric.tendsto_atTop.mp ( ha m ) 1 zero_lt_one;
      use 1; filter_upwards [ Filter.eventually_ge_atTop C, Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_neg, mul_comm ];
      rw [ inv_eq_one_div, le_div_iff₀ ] <;> first | positivity | linarith [ hC n hn ] ;
    exact BigOpow.mono h_bound ( by linarith );
  · intro h k;
    obtain ⟨ C, hC ⟩ := h ( k + 1 );
    refine' squeeze_zero_norm' _ _;
    use fun n => C * ( n : ℝ ) ^ ( - ( k + 1 ) : ℤ ) * ( n : ℝ ) ^ k;
    · filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' using by simpa [ mul_comm, abs_mul, abs_of_nonneg ( by positivity : 0 ≤ ( n : ℝ ) ^ k ) ] using mul_le_mul_of_nonneg_left hn ( by positivity : 0 ≤ ( n : ℝ ) ^ k ) ;
    · norm_num [ zpow_add₀, zpow_neg ];
      norm_num [ zpow_add₀, zpow_neg, mul_assoc ];
      norm_num [ ← zpow_natCast, ← zpow_add' ];
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-! ## `pval` basics -/

/-- The summand defining `pval` has finite support (bounded below by the order, above
by `N`). -/
theorem pval_support_finite (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    (Function.support
      (fun k : ℤ => if k ≤ N then (f.coeff k : ℝ) * (n : ℝ) ^ (-k) else 0)).Finite := by
  apply Set.Finite.subset (Set.finite_Icc f.order N)
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  split_ifs at hk with h
  · refine ⟨?_, h⟩
    by_contra hlt
    push_neg at hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt] at hk
    simp at hk
  · simp at hk

@[simp] theorem pval_zero (N : ℤ) (n : ℕ) : pval (0 : ℚ⸨X⸩) N n = 0 := by
  unfold QPCF.pval; norm_num;

theorem pval_add (f g : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval (f + g) N n = pval f N n + pval g N n := by
  convert finsum_add_distrib _ _;
  · unfold pval; simp +decide [ add_mul ] ;
    rw [ finsum_congr ];
    intro x; by_cases hx : x ≤ N <;> simp +decide [ hx ] ;
  · convert pval_support_finite f N n;
    split_ifs <;> simp +decide [ * ];
  · convert pval_support_finite g N n;
    split_ifs <;> simp +decide [ * ]

theorem pval_neg (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval (-f) N n = - pval f N n := by
  unfold pval
  simp [mul_neg] at *;
  rw [ ← finsum_neg_distrib ];
  congr! 2 with k ; by_cases hk : k ≤ N <;> simp +decide [ hk ]

/-
For each fixed order `N`, the Poincaré partial sum is polynomially bounded in `n`.
-/
theorem pval_polyBounded (f : ℚ⸨X⸩) (N : ℤ) : PolyBounded (fun n => pval f N n) := by
  -- For each fixed order `N`, the Poincaré partial sum is polynomially bounded in `n`.
  have h_pval_polyBounded : ∀ N : ℤ, ∃ C d, ∀ n ≥ 1, |pval f N n| ≤ C * n ^ d := by
    intro N
    have h_sum_finite : ∀ n ≥ 1, |pval f N n| ≤ ∑ k ∈ Finset.Icc (f.order) N, |(f.coeff k : ℝ)| * (n : ℝ) ^ (-k) := by
      intro n hn
      have h_sum_finite : pval f N n = ∑ k ∈ Finset.Icc (f.order) N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
        convert finsum_mem_finset_eq_sum _ _ using 2;
        unfold pval;
        congr! 1;
        ext k; by_cases hk : k ≤ N <;> by_cases hk' : order f ≤ k <;> simp +decide [ hk, hk' ] ;
        exact Or.inl <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
      exact h_sum_finite ▸ le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun _ _ => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ n ^ ( -_ : ℤ ) ) ] );
    use ∑ k ∈ Finset.Icc ( f.order ) N, |( f.coeff k : ℝ )|, -f.order |> Int.toNat;
    intro n hn; refine le_trans ( h_sum_finite n hn ) ?_; rw [ Finset.sum_mul _ _ _ ] ; refine Finset.sum_le_sum fun k hk => ?_; gcongr;
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le ( Nat.one_le_cast.mpr hn ) ( show ( -k : ℝ ) ≤ ( -order f |> Int.toNat ) by exact_mod_cast by linarith [ Finset.mem_Icc.mp hk, Int.self_le_toNat ( -order f ) ] );
  exact h_pval_polyBounded N |> fun ⟨ C, d, hC ⟩ => ⟨ C, d, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => hC n hn ⟩ ⟩

/-
The Poincaré partial sum written as a finite `Finset.Icc` sum.
-/
theorem pval_eq_finset_sum (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval f N n = ∑ k ∈ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
  unfold QPCF.pval;
  convert finsum_mem_finset_eq_sum _ _ using 2;
  ext; by_cases hk : order f ≤ ‹ℤ› <;> by_cases hk' : ‹ℤ› ≤ N <;> simp +decide [ hk, hk' ] ;
  exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_not_ge hk

/-
Sharp polynomial bound: `pval f N n = O(n^{-order f})`.
-/
theorem pval_bigOpow (f : ℚ⸨X⸩) (N : ℤ) : BigOpow (fun n => pval f N n) (-f.order) := by
  refine' ⟨ ∑ k ∈ Finset.Icc f.order N, |( f.coeff k : ℝ )|, _ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using by rw [ pval_eq_finset_sum ] ; exact le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( by rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_le_sum fun k hk => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0:ℝ ) ≤ n ^ ( -k ) ) ] ; exact mul_le_mul_of_nonneg_left ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk ] ) ) ( by positivity ) ) ;

/-
The core algebraic estimate behind `Governs.mul`: the product of two truncated
Poincaré sums (to a large order `M`) agrees with the truncated product to order `N`,
up to `O(n^{-(N+1)})`.
-/
theorem pval_mul_sub_bigOpow (f g : ℚ⸨X⸩) (N M : ℤ)
    (hM1 : N ≤ M) (hM2 : N - f.order ≤ M) (hM3 : N - g.order ≤ M) :
    BigOpow (fun n => pval f M n * pval g M n - pval (f * g) N n) (-(N + 1)) := by
  have h_diff : ∀ n : ℕ, n ≥ 1 → pval f M n * pval g M n - pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j > N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
    intro n hn;
    have h_diff : pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j ≤ N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
      rw [ pval_eq_finset_sum ];
      have h_coeff : ∀ k ∈ Finset.Icc (order (f * g)) N, (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i : ℚ) * (g.coeff j : ℚ) else 0 := by
        intro k hk
        have h_coeff : (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i : ℚ) * (g.coeff j : ℚ) else 0 := by
          have h_support : ∀ i j : ℤ, i + j = k → (f.coeff i : ℚ) * (g.coeff j : ℚ) ≠ 0 → i ∈ Finset.Icc (order f) M ∧ j ∈ Finset.Icc (order g) M := by
            intros i j hij h_nonzero
            have h_i : order f ≤ i := by
              exact le_of_not_gt fun hi => by rw [ HahnSeries.coeff_eq_zero_of_lt_order hi ] at h_nonzero; aesop;
            have h_j : order g ≤ j := by
              exact HahnSeries.order_le_of_coeff_ne_zero ( by aesop )
            have h_i_le_M : i ≤ M := by
              linarith [ Finset.mem_Icc.mp hk ]
            have h_j_le_M : j ≤ M := by
              linarith [ Finset.mem_Icc.mp hk ]
            exact ⟨Finset.mem_Icc.mpr ⟨h_i, h_i_le_M⟩, Finset.mem_Icc.mpr ⟨h_j, h_j_le_M⟩⟩
          rw [ ← Finset.sum_product' ];
          rw [ ← Finset.sum_filter ];
          refine' Finset.sum_subset _ _ <;> simp_all +decide [ Finset.subset_iff ];
          · exact fun i j hi hj hij => h_support i j hij hi hj;
          · tauto;
        exact h_coeff;
      rw [ Finset.sum_congr rfl fun k hk => by rw [ h_coeff k hk ] ];
      simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum ];
      rw [ Finset.sum_comm, Finset.sum_congr rfl ];
      intro i hi; rw [ Finset.sum_comm ] ; refine' Finset.sum_congr rfl fun j hj => _ ; split_ifs <;> simp_all +decide [ zpow_add₀, zpow_neg ] ;
      · rw [ Finset.sum_eq_single ( i + j ) ] <;> simp_all +decide [ zpow_add₀, zpow_neg ];
        · exact Or.inl ( by rw [ ← zpow_neg ] ; ring );
        · exact fun k hk₁ hk₂ hk₃ => Or.inl fun hk₄ => False.elim <| hk₃ <| hk₄.symm;
        · intro h; contrapose! h; simp_all +decide [ order_mul ] ;
          have h_order : order (f * g) ≤ order f + order g := by
            by_cases hf : f = 0 <;> by_cases hg : g = 0 <;> simp_all +decide [ order_mul ];
          linarith;
      · exact Finset.sum_eq_zero fun x hx => by rw [ if_neg ( by linarith [ Finset.mem_Icc.mp hx ] ) ] ; ring;
    rw [ h_diff, pval_eq_finset_sum, pval_eq_finset_sum ];
    simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum, mul_assoc, mul_left_comm, zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ];
    rw [ ← Finset.sum_sub_distrib ] ; congr ; ext i ; rw [ ← Finset.sum_sub_distrib ] ; congr ; ext j ; split_ifs <;> ring <;> linarith;
  -- Bound the absolute value of the difference by the sum of the absolute values of the terms.
  have h_abs_diff : ∀ n : ℕ, n ≥ 1 → |pval f M n * pval g M n - pval (f * g) N n| ≤ ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j > N then |(f.coeff i : ℝ) * (g.coeff j : ℝ)| * (n : ℝ) ^ (-(N + 1)) else 0) := by
    intros n hn
    rw [h_diff n hn];
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _ |> le_trans <| Finset.sum_le_sum fun j hj => _ );
    split_ifs <;> norm_num [ abs_mul ];
    exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast ) ( by linarith ) ) ( by positivity );
  refine' ⟨ ∑ i ∈ Finset.Icc ( order f ) M, ∑ j ∈ Finset.Icc ( order g ) M, if i + j > N then |↑ ( f.coeff i ) * ↑ ( g.coeff j )| else 0, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ⟩;
  convert h_abs_diff n hn using 1 ; simp +decide [ Finset.sum_mul _ _ _ ]

/-! ## Governance: algebraic closure -/

theorem Governs.zero : Governs (0 : ℚ⸨X⸩) (fun _ => 0) := by
  -- By definition of Governs, we need to show that for every N, the difference between the sequence and the partial sum is O(n^{-(N+1)}).
  intro N
  use 0
  simp [pval]

theorem Governs.one : Governs (1 : ℚ⸨X⸩) (fun _ => 1) := by
  intro N
  by_cases hN : 0 ≤ N;
  · use 0; norm_num [ pval ];
    use 1; intro b hb; erw [ finsum_eq_sum_of_support_subset ] <;> norm_num;
    case s => exact { 0 };
    · aesop;
    · intro x hx; contrapose! hx; aesop;
  · refine' ⟨ 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ⟩;
    simp +decide [ pval ];
    rw [ finsum_eq_zero_of_forall_eq_zero ] <;> norm_num;
    · exact one_le_zpow₀ ( by norm_cast ) ( by linarith );
    · intro x; by_cases hx : x = 0 <;> simp +decide [ hx, hN ] ;

theorem Governs.polyBounded {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) : PolyBounded a := by
  have := @h 0;
  convert BigOpow.polyBounded this |> PolyBounded.add <| pval_polyBounded f 0 using 1 ; ext n ; ring

theorem Governs.add {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g b) : Governs (f + g) (fun n => a n + b n) := by
  -- Apply the additivity of BigOpow to combine the remainders.
  intros N
  apply BigOpow.add (hf N) (hg N) |> fun h => by
    convert h using 2 ; simp +decide [ pval_add ] ; ring

theorem Governs.neg {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) :
    Governs (-f) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N;
  use C;
  simp_all +decide [ pval_neg ];
  exact ⟨ hC.choose, fun n hn => by rw [ neg_add_eq_sub, abs_sub_comm ] ; exact hC.choose_spec n hn ⟩

theorem Governs.mul {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g b) : Governs (f * g) (fun n => a n * b n) := by
  intro N
  set M : ℤ :=
    (Int.natAbs N : ℤ) + (Int.natAbs f.order : ℤ) + (Int.natAbs g.order : ℤ) + 1 with hMdef
  have hM1 : N ≤ M := by omega
  have hM2 : N - f.order ≤ M := by omega
  have hM3 : N - g.order ≤ M := by omega
  have hmain := pval_mul_sub_bigOpow f g N M hM1 hM2 hM3
  have h1 : BigOpow (fun n => pval f M n * (b n - pval g M n)) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (pval_bigOpow f M) (hg M)) (by omega)
  have h2 : BigOpow (fun n => (a n - pval f M n) * pval g M n) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (hf M) (pval_bigOpow g M)) (by omega)
  have h3 : BigOpow (fun n => (a n - pval f M n) * (b n - pval g M n)) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (hf M) (hg M)) (by omega)
  have key : (fun n => a n * b n - pval (f * g) N n)
      = fun n => ((pval f M n * pval g M n - pval (f * g) N n)
          + pval f M n * (b n - pval g M n)) + (a n - pval f M n) * pval g M n
          + (a n - pval f M n) * (b n - pval g M n) := by
    funext n; ring
  rw [key]
  exact BigOpow.add (BigOpow.add (BigOpow.add hmain h1) h2) h3

/-! ## Governance: uniqueness and compatibility with `∼` -/

/-
If `(aₙ)` is negligible relative to the truncated Poincaré sums of `f`, then
`f = 0`.
-/
theorem Governs.eq_zero_of_negligible {f : ℚ⸨X⸩} (h : Governs f (fun _ => 0)) :
    f = 0 := by
  contrapose! h;
  intro H
  obtain ⟨C, hC⟩ := H (f.order);
  -- By definition of $pval$, we have $pval f (order f) n = (f.coeff (order f) : ℝ) * (n : ℝ) ^ (-(order f))$.
  have hpval : ∀ n ≥ 1, pval f (order f) n = (f.coeff (order f) : ℝ) * (n : ℝ) ^ (-(order f)) := by
    intro n hn
    simp [pval];
    rw [ finsum_eq_single ];
    case a => exact order f;
    · norm_num;
    · intro x hx; by_cases hx' : x ≤ order f <;> simp_all +decide [ HahnSeries.coeff_eq_zero_of_lt_order ] ;
      · exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_le_of_ne hx' hx;
      · simp +decide [ hx', not_le_of_gt hx' ];
  -- Substitute $pval f (order f) n$ into the inequality.
  have h_subst : ∀ᶠ n : ℕ in atTop, |(f.coeff (order f) : ℝ)| * (n : ℝ) ^ (-(order f)) ≤ C * (n : ℝ) ^ (-(order f + 1)) := by
    filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_nonneg ];
  -- Divide both sides of the inequality by $n^{-(order f)}$.
  have h_div : ∀ᶠ n : ℕ in atTop, |(f.coeff (order f) : ℝ)| ≤ C * (n : ℝ) ^ (-1 : ℤ) := by
    filter_upwards [ h_subst, Filter.eventually_gt_atTop 0 ] with n hn hn' ; convert le_div_iff₀ ( by positivity ) |>.2 hn using 1 ; group;
    rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring;
  norm_num [ zpow_neg_one ] at *;
  obtain ⟨ a, ha ⟩ := h_div;
  exact absurd ( le_of_tendsto_of_tendsto tendsto_const_nhds ( tendsto_const_nhds.mul ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) ( Filter.eventually_atTop.mpr ⟨ a, ha ⟩ ) ) ( by norm_num [ show f.coeff ( order f ) ≠ 0 from by aesop ] )

/-
**Uniqueness of the governing series.**
-/
theorem Governs.unique {f g : ℚ⸨X⸩} {a : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g a) : f = g := by
  -- From hf : Governs f a and hg : Governs g a, form Governs.add hf (Governs.neg hg) : Governs (f + -g) (fun n => a n + - a n).
  have h_add_neg : Governs (f + -g) (fun n => a n + - a n) := by
    convert Governs.add hf ( Governs.neg hg ) using 1;
  -- Apply Governs.eq_zero_of_negligible to get f + -g = 0.
  have h_eq_zero : f + -g = 0 := by
    apply Governs.eq_zero_of_negligible;
    simpa using h_add_neg;
  simpa using eq_neg_of_add_eq_zero_left h_eq_zero

/-
A sequence equivalent to a governed one is governed by the same series.
-/
theorem Governs.congr {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hab : AsymEquiv a b) : Governs f b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval f N n) + (b n - a n)) (-(N + 1)) := by
    exact BigOpow.add ( hf N ) ( negligible_iff_bigOpow.mp ( AsymEquiv.symm hab ) _ ) |> fun ⟨ C, hC ⟩ => ⟨ C, hC ⟩
  generalize_proofs at *; (
  convert h_sum using 2 ; ring!;)

/-
Two sequences governed by the *same* series are asymptotically equivalent.
-/
theorem Governs.asymEquiv_of_eq {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : Governs f a) (hb : Governs f b) : AsymEquiv a b := by
  rw [ AsymEquiv, negligible_iff_bigOpow ];
  intro k; specialize ha ( k - 1 ) ; specialize hb ( k - 1 ) ; simp_all +decide [ sub_eq_add_neg ] ;
  obtain ⟨ C₁, hC₁ ⟩ := ha; obtain ⟨ C₂, hC₂ ⟩ := hb; use C₁ + C₂; filter_upwards [ hC₁, hC₂ ] with n hn₁ hn₂; rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ] ;

/-
Governance by `0` is exactly negligibility.
-/
theorem governs_zero_iff {a : ℕ → ℝ} : Governs (0 : ℚ⸨X⸩) a ↔ Negligible a := by
  constructor;
  · intro h;
    simp_all +decide [ Governs, BigOpow ];
    convert negligible_iff_bigOpow.mpr _;
    intro k; obtain ⟨ C, N, hC ⟩ := h ( k - 1 ) ; exact ⟨ C, Filter.eventually_atTop.mpr ⟨ N, fun n hn => by simpa [ neg_add_eq_sub ] using hC n hn ⟩ ⟩ ;
  · intro ha N;
    obtain ⟨ C, hC ⟩ := negligible_iff_bigOpow.mp ha ( N + 1 );
    exact ⟨ C, by simpa [ pval_zero ] using hC ⟩

/-! ## Realizability (surjectivity) -/

/-
Geometric-tail helper: a finite sum of `2^{-k}` over integers `k ≥ 1` is `≤ 2`.
-/
theorem zpow_two_neg_sum_le (S : Finset ℤ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, (2 : ℝ) ^ (-k) ≤ 2 := by
  -- Reindex the integer sum to naturals. Since every k ∈ S has k ≥ 1, the map k ↦ k.toNat is injective on S and (2:ℝ)^(-k) = (1/2)^(k.toNat).
  have h_reindex : ∑ k ∈ S, (2 : ℝ) ^ (-k : ℤ) = ∑ j ∈ Finset.image Int.toNat S, (1 / 2 : ℝ) ^ j := by
    rw [ Finset.sum_image ];
    · refine' Finset.sum_congr rfl fun x hx => _;
      rcases x with ( _ | _ | x ) <;> norm_num at *;
      · ring;
        norm_num;
      · exact absurd ( hS _ hx ) ( by decide );
      · linarith [ hS _ hx, Int.negSucc_lt_zero ( x + 1 ) ];
    · exact fun x hx y hy hxy => by linarith [ Int.toNat_of_nonneg ( by linarith [ hS x hx ] : 0 ≤ x ), Int.toNat_of_nonneg ( by linarith [ hS y hy ] : 0 ≤ y ) ] ;
  exact h_reindex ▸ le_trans ( Summable.sum_le_tsum ( Finset.image Int.toNat S ) ( fun _ _ => by positivity ) ( summable_geometric_two ) ) ( by rw [ tsum_geometric_two ] )

open Classical in
/-- **Borel-type diagonal truncation.**  Realizes a Laurent series `f` as a real sequence:
at step `n`, include the coefficient of exponent `k` only once `n` exceeds the threshold
`(|f_k| + 1)·2^{k⁺}`; this makes the tail geometrically small while keeping every fixed
level eventually complete. -/
noncomputable def borelSeq (f : ℚ⸨X⸩) (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter
      (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)),
    (f.coeff k : ℝ) * (n : ℝ) ^ (-k)

/-
The Borel truncation is governed by `f`.
-/
theorem governs_borelSeq (f : ℚ⸨X⸩) : Governs f (borelSeq f) := by
  intro N
  unfold borelSeq;
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) ∩ Finset.Icc f.order N = Finset.Icc f.order N := by
    have h_eventually_complete : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ∈ Finset.Icc f.order N, (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n := by
      have h_finite : Set.Finite (Set.image (fun k : ℤ => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat)) (Set.Icc (order f) N)) := by
        exact Set.Finite.image _ <| Set.finite_Icc _ _;
      obtain ⟨ M, hM ⟩ := h_finite.bddAbove; use ⌈M⌉₊ + 1; intros n hn k hk; exact le_trans ( hM <| Set.mem_image_of_mem _ <| Finset.mem_Icc.mp hk ) <| by linarith [ Nat.le_ceil M, show ( n : ℝ ) ≥ ⌈M⌉₊ + 1 by exact_mod_cast hn ] ;
    simp_all +decide [ Finset.ext_iff ];
    exact ⟨ h_eventually_complete.choose + Int.toNat N + 1, fun n hn k hk₁ hk₂ => ⟨ by linarith [ Int.self_le_toNat N ], h_eventually_complete.choose_spec n ( by linarith ) k hk₁ hk₂ ⟩ ⟩;
  -- For $n \geq n₀$, we can split the sum into two parts: one over $k \leq N$ and one over $k > N$.
  have h_split : ∀ n ≥ n₀, ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n), (f.coeff k : ℝ) * (n : ℝ) ^ (-k) - pval f N n = ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    intro n hn; rw [ show pval f N n = ∑ k ∈ Finset.Icc ( order f ) N, ( f.coeff k : ℝ ) * n ^ ( -k ) from ?_ ] ;
    · rw [ ← Finset.sum_sdiff <| hn₀ n hn ▸ Finset.inter_subset_left ] ; aesop;
    · exact pval_eq_finset_sum f N n;
  -- For $n \geq n₀$, we can bound the sum over $k > N$.
  have h_bound : ∀ n ≥ n₀ + 1, |∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)|) * (n : ℝ) ^ (-(N + 1)) + 2 * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    have h_bound : ∀ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, |(f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else 2 ^ (-k : ℤ)) * (n : ℝ) ^ (-(N + 1)) := by
      intro k hk
      by_cases hk_le : k ≤ max N 0 + 1;
      · simp_all +decide [ abs_mul, abs_of_nonneg ];
        gcongr;
        rw [ ← zpow_neg ];
        exact zpow_le_zpow_right₀ ( mod_cast by linarith ) ( by linarith [ hk.2 hk.1.1.1 ] );
      · have h_bound : |(f.coeff k : ℝ)| ≤ (n : ℝ) * 2 ^ (-k : ℤ) := by
          rcases k with ( _ | k ) <;> norm_num [ zpow_neg, zpow_ofNat ] at *;
          · rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> first | positivity | nlinarith [ pow_pos ( zero_lt_two' ℝ ) ‹_› ] ;
          · linarith [ Int.negSucc_lt_zero k, le_max_left N 0, le_max_right N 0 ];
        rw [ if_neg hk_le, abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ n ^ ( -k ) ) ];
        refine le_trans ( mul_le_mul_of_nonneg_right h_bound <| by positivity ) ?_;
        rw [ mul_assoc, mul_comm ];
        rw [ mul_assoc, ← zpow_add_one₀ ( by norm_cast; linarith ) ];
        exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast; linarith ) ( by linarith [ le_max_left N 0, le_max_right N 0 ] ) ) ( by positivity );
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum h_bound ) _ );
    have h_sum_bound : ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else 2 ^ (-k : ℤ)) ≤ ∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)| + ∑ k ∈ Finset.filter (fun k => k > max N 0 + 1) (Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N), 2 ^ (-k : ℤ) := by
      rw [ Finset.sum_ite ];
      gcongr;
      · grind;
      · exact fun h => not_le.mp h;
    have h_sum_bound : ∑ k ∈ Finset.filter (fun k => k > max N 0 + 1) (Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N), (2 : ℝ) ^ (-k : ℤ) ≤ 2 := by
      apply zpow_two_neg_sum_le;
      grind;
    rw [ ← Finset.sum_mul _ _ _ ];
    rw [ ← add_mul ] ; gcongr ; linarith;
  use ( ∑ k ∈ Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ), |↑ ( f.coeff k )| ) + 2;
  filter_upwards [ Filter.eventually_ge_atTop ( n₀ + 1 ) ] with n hn using by rw [ h_split n ( by linarith ) ] ; exact le_trans ( h_bound n hn ) ( by rw [ add_mul ] ) ;

/-- **Realizability.**  Every Laurent series governs some real sequence. -/
theorem Governs.exists (f : ℚ⸨X⸩) : ∃ a : ℕ → ℝ, Governs f a :=
  ⟨borelSeq f, governs_borelSeq f⟩

end QPCF