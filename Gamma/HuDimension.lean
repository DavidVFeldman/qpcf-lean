import Gamma.AuxLemmas
import Gamma.PartialQuotients
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Fractional parts of complete quotients: Hu's question at a fixed depth

For `a` governed at every regime of `B` by an irrational family and a fixed depth `m`,
let `bₙ = {aₙ^{(m)}}` (`fractIter a m`).  Then:

* `bₙ` stays within `C/n` of a finite set for all large `n` (`hu_finite_clusters`);
* the closure of `{bₙ}` is countable and has Hausdorff dimension `0`
  (`hu_closure_countable`, `hu_dimH_closure`);
* `{bₙ}` is covered by `O(δ^{-1/2})` intervals of radius `δ`, so its upper
  box-counting dimension is at most `1/2` (`hu_covering`).

The general statements behind these: a bounded sequence governed at every regime has
finitely many cluster values, approached at rate `O(1/n)` (`finite_clusters_of_govGamma`);
the closure of such a sequence adds only cluster values (`closure_range_subset`); and a
rate `O(n^{-e})` gives covering numbers `O(δ^{-1/(1+e)})` (`covering_bound`).
-/

namespace QPCF.Gamma

open Filter Topology
open scoped LaurentSeries BigOperators

set_option autoImplicit false

variable (B : GoverningStructure)

/-! ## Finite unions and members of regimes -/

theorem biUnion_mem_B {ι : Type*} (t : Finset ι) (S : ι → BSet B) :
    (⋃ i ∈ t, (S i).1) ∈ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using empty_mem B
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact B.union_mem (S a).2 ih

theorem infinite_of_mem {U : gammaRemainder B} {S : BSet B} (h : U.1.Mem S) :
    S.1.Infinite := by
  intro hfin
  have h0 := (basicClopen_eq_empty_iff B S).mpr hfin
  have hU : U ∈ basicClopen B S := h
  rw [h0] at hU
  exact hU

/-! ## One regime: a bounded governed sequence has a limit, approached at rate `O(1/n)` -/

theorem govAtGamma_bounded_const {U : gammaRemainder B} {g : ℚ⸨X⸩} {b : ℕ → ℝ}
    (h : GovAtGamma B U g b) (K : ℝ) (hK : ∀ n, |b n| ≤ K) :
    ∃ c C : ℝ, ∃ S : BSet B, U.1.Mem S ∧ ∀ n ∈ S.1, 1 ≤ n → |b n - c| ≤ C / n := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  by_cases hord : 0 ≤ g.order
  · obtain ⟨C, S, hS, hb⟩ := h 0
    refine ⟨(g.coeff 0 : ℝ), C, S, hS, fun n hn hn1 => ?_⟩
    have hp : QPCF.pval g 0 n = (g.coeff 0 : ℝ) := by
      rw [QPCF.pval_eq_finset_sum, Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k hk hk0
        rw [Finset.mem_Icc] at hk
        omega
      · intro h0
        rw [Finset.mem_Icc] at h0
        have hlt : (0 : ℤ) < g.order := by omega
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt]
        simp
    have hb' := hb n hn hn1
    rw [hp] at hb'
    have e : (n : ℝ) ^ (-((0 : ℤ) + 1)) = (n : ℝ)⁻¹ := by simp
    rw [e] at hb'
    rwa [div_eq_mul_inv]
  · exfalso
    push_neg at hord
    set k : ℤ := g.order with hkdef
    have hg : g ≠ 0 := by
      intro h0
      rw [hkdef, h0, HahnSeries.order_zero] at hord
      exact lt_irrefl _ hord
    have hγ : g.coeff k ≠ 0 := HahnSeries.coeff_order_ne_zero hg
    obtain ⟨C, S, hS, hb⟩ := h k
    have hγr : (0 : ℝ) < |(g.coeff k : ℝ)| := abs_pos.mpr (by exact_mod_cast hγ)
    obtain ⟨n, hnS, hnbig⟩ := (infinite_of_mem B hS).exists_gt
      (⌈(K + |C|) / |(g.coeff k : ℝ)|⌉₊ + 1)
    have hn1 : 1 ≤ n := by omega
    have hb' := hb n hnS hn1
    have hp : QPCF.pval g k n = (g.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
      rw [QPCF.pval_eq_finset_sum, ← hkdef, Finset.Icc_self, Finset.sum_singleton]
    rw [hp] at hb'
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hxpos : (0 : ℝ) < n := by linarith
    set y : ℝ := (n : ℝ) ^ (-(k + 1)) with hy
    have hy1 : 1 ≤ y := one_le_zpow₀ hx (by omega)
    have hsplit : (n : ℝ) ^ (-k) = (n : ℝ) * y := by
      rw [hy, show -k = 1 + (-(k + 1)) by ring, zpow_add₀ hxpos.ne', zpow_one]
    rw [hsplit] at hb'
    have h1 : |(g.coeff k : ℝ)| * ((n : ℝ) * y) ≤ K + |C| * y := by
      have t1 := abs_sub_abs_le_abs_sub ((g.coeff k : ℝ) * ((n : ℝ) * y)) (b n)
      rw [abs_sub_comm] at t1
      have t2 : |(g.coeff k : ℝ) * ((n : ℝ) * y)| =
          |(g.coeff k : ℝ)| * ((n : ℝ) * y) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * y)]
      have t3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      linarith [hK n]
    have h2 : |(g.coeff k : ℝ)| * (n : ℝ) ≤ K + |C| := by
      have : (|(g.coeff k : ℝ)| * (n : ℝ)) * y ≤ (K + |C|) * y := by
        have : K ≤ K * y := le_mul_of_one_le_right hK0 hy1
        nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have h3 : (K + |C|) / |(g.coeff k : ℝ)| < n := by
      have := Nat.le_ceil ((K + |C|) / |(g.coeff k : ℝ)|)
      have h4 : ((⌈(K + |C|) / |(g.coeff k : ℝ)|⌉₊ : ℕ) : ℝ) + 1 < n := by exact_mod_cast hnbig
      linarith
    rw [div_lt_iff₀ hγr] at h3
    linarith

/-! ## All regimes: finitely many cluster values -/

/-- **Finitely many cluster values.**  A bounded sequence governed at every regime stays
within `C/n` of a finite set for all large `n`. -/
theorem finite_clusters_of_govGamma {F : C(gammaRemainder B, ℚ⸨X⸩)} {b : ℕ → ℝ}
    (hgov : GovGamma B F b) (K : ℝ) (hK : ∀ n, |b n| ≤ K) :
    ∃ (c : Finset ℝ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ x ∈ c, |b n - x| ≤ C / n := by
  classical
  choose c C S hS hb using fun U => govAtGamma_bounded_const B (hgov U) K hK
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U => basicClopen B (S U)) (fun U => (basicClopen_isClopen B (S U)).isOpen)
    (fun U _ => Set.mem_iUnion.mpr ⟨U, hS U⟩)
  set D : Set ℕ := ⋃ U ∈ t, (S U).1 with hD
  have hDB : D ∈ B := biUnion_mem_B B t S
  have hfin : Dᶜ.Finite := by
    by_contra hinf
    obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B (B.compl_mem hDB) hinf
    obtain ⟨U, hUt, hVU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ V))
    have hVS : V.1.Mem (S U) := hVU
    have hint := V.1.inter_mem hVS hV
    have hempty : V.1.Mem ⟨∅, empty_mem B⟩ := by
      refine V.1.superset_mem ?_ hint
      rintro n ⟨hn1, hn2⟩
      exact hn2 (Set.mem_iUnion₂.mpr ⟨U, hUt, hn1⟩)
    have hV0 : V ∈ basicClopen B ⟨∅, empty_mem B⟩ := hempty
    rw [basicClopen_empty] at hV0
    exact hV0
  refine ⟨t.image c, ∑ U ∈ t, |C U|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  obtain ⟨Nb, hNb⟩ := Set.Finite.bddAbove hfin
  have hev : ∀ᶠ n in atTop, n ∉ Dᶜ := by
    filter_upwards [eventually_gt_atTop Nb] with n hn hmem
    have := hNb hmem
    omega
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnD : n ∈ D := by simpa using hn
  obtain ⟨U, hUt, hnU⟩ := Set.mem_iUnion₂.mp hnD
  refine ⟨c U, Finset.mem_image_of_mem c hUt, ?_⟩
  have h1 := hb U n hnU hn1
  have hle : C U ≤ ∑ U ∈ t, |C U| :=
    le_trans (le_abs_self _) (Finset.single_le_sum (f := fun U => |C U|) (fun U _ => abs_nonneg (C U)) hUt)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  exact le_trans h1 (div_le_div_of_nonneg_right hle hnpos.le)

/-! ## Closure and Hausdorff dimension -/

/-- The closure of the values adds only cluster values. -/
theorem closure_range_subset (b : ℕ → ℝ) (c : Finset ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, ∃ x ∈ c, |b n - x| ≤ C / n) :
    closure (Set.range b) ⊆ Set.range b ∪ (c : Set ℝ) := by
  intro y hy
  by_cases hyc : y ∈ (c : Set ℝ)
  · exact Or.inr hyc
  left
  have hcne : (c : Set ℝ).Nonempty := by
    obtain ⟨n, x, hx, _⟩ := h.exists
    exact ⟨x, hx⟩
  have hε : 0 < Metric.infDist y (c : Set ℝ) :=
    ((c.finite_toSet).isClosed.notMem_iff_infDist_pos hcne).mp hyc
  set ε := Metric.infDist y (c : Set ℝ) with hεdef
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h
  set N2 : ℕ := max N1 (⌈2 * C / ε⌉₊ + 1) with hN2
  have hfar : ∀ n, N2 ≤ n → ε / 2 ≤ |y - b n| := by
    intro n hn
    obtain ⟨x, hx, hbx⟩ := hN1 n (le_trans (le_max_left _ _) hn)
    have hdist : ε ≤ |y - x| := by
      have := Metric.infDist_le_dist_of_mem (x := y) (Finset.mem_coe.mpr hx)
      rwa [Real.dist_eq] at this
    have hnbig : (⌈2 * C / ε⌉₊ : ℝ) + 1 ≤ n := by
      have : ⌈2 * C / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by
      have := Nat.cast_nonneg (α := ℝ) ⌈2 * C / ε⌉₊
      linarith
    have hCn : C / n ≤ ε / 2 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      have h1 := Nat.le_ceil (2 * C / ε)
      have h2 : 2 * C / ε < n := by linarith
      rw [div_lt_iff₀ hε] at h2
      nlinarith
    have t1 := abs_sub_abs_le_abs_sub (y - x) (b n - x)
    have t2 : |y - x - (b n - x)| = |y - b n| := by ring_nf
    linarith
  set Fs : Set ℝ := b '' (Set.Iio N2) with hFs
  have hFinfin : Fs.Finite := (Set.finite_Iio N2).image b
  have hyF : y ∈ closure Fs := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨z, ⟨n, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hy (min η (ε / 2)) (by positivity)
    have hn : n < N2 := by
      by_contra hcon
      push_neg at hcon
      have := hfar n hcon
      rw [Real.dist_eq] at hz
      have := min_le_right η (ε / 2)
      linarith
    exact ⟨b n, ⟨n, hn, rfl⟩, lt_of_lt_of_le hz (min_le_left _ _)⟩
  rw [hFinfin.isClosed.closure_eq] at hyF
  obtain ⟨n, _, rfl⟩ := hyF
  exact ⟨n, rfl⟩

theorem closure_countable_of_clusters (b : ℕ → ℝ) (c : Finset ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, ∃ x ∈ c, |b n - x| ≤ C / n) :
    (closure (Set.range b)).Countable :=
  ((Set.countable_range b).union c.countable_toSet).mono (closure_range_subset b c C hC h)

/-! ## Covering numbers -/

/-- **Covering bound.**  If for `n ≥ N₀` every `bₙ` lies within `C' n^{-e}` of the finite
set `c`, then for `0 < δ ≤ 1` the values are covered by at most `K δ^{-1/(1+e)}` points
at distance `≤ δ`; so the upper box-counting dimension of `{bₙ}` is at most `1/(1+e)`. -/
theorem covering_bound (b : ℕ → ℝ) (c : Finset ℝ) (C' : ℝ) (hC' : 0 ≤ C') (e : ℕ) (he : 1 ≤ e)
    (N0 : ℕ) (h : ∀ n, N0 ≤ n → 1 ≤ n → ∃ x ∈ c, |b n - x| ≤ C' / (n : ℝ) ^ e) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ P : Finset ℝ,
      (P.card : ℝ) ≤ K * δ ^ (-(1 / ((e : ℝ) + 1))) ∧ ∀ n, ∃ p ∈ P, |b n - p| ≤ δ := by
  classical
  refine ⟨3 + N0 + c.card * (2 * C' + 3), fun δ hδ hδ1 => ?_⟩
  set s : ℝ := 1 / ((e : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  set D : ℝ := δ ^ (-s) with hDdef
  have hD1 : 1 ≤ D := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hDpos : 0 < D := by linarith
  -- `D^e · D · δ = 1`
  have hDe : D ^ e * D * δ = 1 := by
    have h1 : D ^ e * D = D ^ (e + 1) := (pow_succ D e).symm
    have h2 : D ^ (e + 1) = δ ^ (-s * ((e + 1 : ℕ) : ℝ)) := by
      rw [hDdef, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have h3 : -s * ((e + 1 : ℕ) : ℝ) = -1 := by
      rw [hs]; push_cast; field_simp
    rw [h1, h2, h3, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hδ.ne'
  set M : ℕ := ⌈D⌉₊ with hM
  have hMD : D ≤ M := Nat.le_ceil D
  have hMD2 : (M : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hDpos.le).le
  set J : ℕ := ⌈C' * D⌉₊ with hJ
  have hJ1 : C' * D ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ C' * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set P : Finset ℝ := (Finset.range (max M N0 + 1)).image b ∪
    (c ×ˢ Finset.Icc (-(J : ℤ)) J).image (fun p => p.1 + (p.2 : ℝ) * δ) with hP
  refine ⟨P, ?_, ?_⟩
  · have hc1 : (P.card : ℝ) ≤ (max M N0 + 1 : ℕ) + c.card * (2 * J + 1) := by
      have : P.card ≤ (max M N0 + 1) + c.card * (2 * J + 1) := by
        rw [hP]
        refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
        · exact le_trans Finset.card_image_le (by simp)
        · refine le_trans Finset.card_image_le ?_
          rw [Finset.card_product, Int.card_Icc]
          have h3 : ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 := by omega
          rw [h3]
      exact_mod_cast this
    have hmax : ((max M N0 + 1 : ℕ) : ℝ) ≤ (M : ℝ) + N0 + 1 := by
      have : max M N0 ≤ M + N0 := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have : max M N0 + 1 ≤ M + N0 + 1 := by omega
      exact_mod_cast this
    have hcard0 : (0 : ℝ) ≤ c.card := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    calc (P.card : ℝ) ≤ (max M N0 + 1 : ℕ) + c.card * (2 * J + 1) := hc1
      _ ≤ (D + 1 + N0 + 1) + c.card * (2 * (C' * D + 1) + 1) := by
          have hJc := mul_le_mul_of_nonneg_left hJ2 hcard0
          have hmax' : ((max M N0 + 1 : ℕ) : ℝ) ≤ D + 1 + N0 + 1 := by linarith
          nlinarith
      _ ≤ (3 + N0 + c.card * (2 * C' + 3)) * D := by
          nlinarith [mul_le_mul_of_nonneg_left hD1 hN0,
            mul_le_mul_of_nonneg_left hD1 hcard0,
            mul_le_mul_of_nonneg_left hD1 (mul_nonneg hcard0 hC')]
  · intro n
    by_cases hn : n ≤ max M N0
    · exact ⟨b n, Finset.mem_union_left _ (Finset.mem_image_of_mem b
        (Finset.mem_range.mpr (by omega))), by simp [hδ.le]⟩
    · push_neg at hn
      have hnM : M < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hnN : N0 ≤ n := le_trans (le_max_right _ _) hn.le
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) ≤ M := le_trans hD1 hMD
        have : 1 ≤ M := by exact_mod_cast this
        omega
      obtain ⟨x, hx, hbx⟩ := h n hnN hn1
      have hMpos : (0 : ℝ) < M := by linarith
      have hMn : (M : ℝ) ≤ n := by exact_mod_cast hnM.le
      have hbound : |b n - x| ≤ (J : ℝ) * δ := by
        refine le_trans hbx ?_
        have h1 : C' / (n : ℝ) ^ e ≤ C' / (M : ℝ) ^ e :=
          div_le_div_of_nonneg_left hC' (by positivity) (pow_le_pow_left₀ hMpos.le hMn e)
        have h2 : C' / (M : ℝ) ^ e ≤ C' / D ^ e :=
          div_le_div_of_nonneg_left hC' (by positivity) (pow_le_pow_left₀ hDpos.le hMD e)
        have h3 : C' / D ^ e = C' * D * δ := by
          rw [div_eq_iff (pow_pos hDpos e).ne']
          linear_combination (-C') * hDe
        rw [h3] at h2
        have h4 : C' * D * δ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right hJ1 hδ.le
        linarith
      set j : ℤ := round ((b n - x) / δ) with hj
      have hround : |(b n - x) / δ - j| ≤ 1 / 2 := abs_sub_round _
      have hjJ : |(j : ℝ)| ≤ (J : ℝ) + 1 / 2 := by
        have t1 : |(b n - x) / δ| ≤ J := by
          rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
          exact hbound
        have t2 := abs_sub_abs_le_abs_sub ((j : ℝ)) ((b n - x) / δ)
        rw [abs_sub_comm (j : ℝ)] at t2
        linarith
      have hjmem : j ∈ Finset.Icc (-(J : ℤ)) J := by
        rw [Finset.mem_Icc]
        have hlt : |(j : ℝ)| < (J : ℝ) + 1 := by linarith
        have hlt' : |j| < (J : ℤ) + 1 := by exact_mod_cast hlt
        constructor <;> [linarith [neg_abs_le j]; linarith [le_abs_self j]]
      refine ⟨x + (j : ℝ) * δ, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, j), Finset.mem_product.mpr ⟨hx, hjmem⟩, rfl⟩), ?_⟩
      have e1 : b n - (x + (j : ℝ) * δ) = δ * ((b n - x) / δ - j) := by
        field_simp
        ring
      rw [e1, abs_mul, abs_of_pos hδ]
      nlinarith

/-! ## The fractional parts of the complete quotients -/

/-- `bₙ = {aₙ^{(m)}}`. -/
noncomputable def fractIter (a : ℕ → ℝ) (m : ℕ) : ℕ → ℝ :=
  fun n => Int.fract (realGaussIter m (a n))

theorem fractIter_mem {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ} (hgov : GovGamma B F a)
    (hirr : ∀ U, ¬ IsRat (F U)) (m : ℕ) : fractIter a m ∈ SGovGamma B := by
  obtain ⟨h1, _, h2, _⟩ := gamma_partialQuotients_of_irrational hgov hirr m
  have h := (SgovGammaSubring B).sub_mem h1 h2
  exact h

theorem fractIter_abs_le (a : ℕ → ℝ) (m n : ℕ) : |fractIter a m n| ≤ 1 := by
  unfold fractIter
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

/-- Clamping to `[0, 1]` moves no point of `[0, 1]` farther from `x`. -/
theorem abs_sub_clamp_le {b x : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |b - max 0 (min x 1)| ≤ |b - x| := by
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total x 0 with h0 | h0
    · rw [max_eq_left h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - 0),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - x)]
      linarith
    · rw [max_eq_right h0]
  · rw [min_eq_right h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      abs_of_nonpos (by linarith : b - 1 ≤ 0), abs_of_nonpos (by linarith : b - x ≤ 0)]
    linarith

/-- **Finitely many cluster values in `[0, 1]`** for `{aₙ^{(m)}}`. -/
theorem hu_finite_clusters {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (m : ℕ) :
    ∃ (c : Finset ℝ) (C : ℝ), 0 ≤ C ∧ (∀ x ∈ c, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᶠ n in atTop, ∃ x ∈ c, |fractIter a m n - x| ≤ C / n := by
  classical
  obtain ⟨Fb, hFb⟩ := fractIter_mem B hgov hirr m
  obtain ⟨c, C, hC, h⟩ := finite_clusters_of_govGamma B hFb 1 (fractIter_abs_le a m)
  refine ⟨c.image (fun x => max 0 (min x 1)), C, hC, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  · filter_upwards [h] with n hn
    obtain ⟨x, hx, hbx⟩ := hn
    have hb0 : 0 ≤ fractIter a m n := by unfold fractIter; exact Int.fract_nonneg _
    have hb1 : fractIter a m n ≤ 1 := by unfold fractIter; exact (Int.fract_lt_one _).le
    exact ⟨_, Finset.mem_image_of_mem _ hx, le_trans (abs_sub_clamp_le hb0 hb1) hbx⟩

/-- **Countable closure** for `{aₙ^{(m)}}`. -/
theorem hu_closure_countable {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (m : ℕ) :
    (closure (Set.range (fractIter a m))).Countable := by
  obtain ⟨c, C, hC, -, h⟩ := hu_finite_clusters B hgov hirr m
  exact closure_countable_of_clusters _ c C hC h

/-- **Hausdorff dimension `0`** (Hu's question at a fixed depth). -/
theorem hu_dimH_closure {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (m : ℕ) :
    dimH (closure (Set.range (fractIter a m))) = 0 :=
  (hu_closure_countable B hgov hirr m).dimH_zero

/-- **Covering numbers `O(δ^{-1/2})`** for `{aₙ^{(m)}}`. -/
theorem hu_covering {F : C(gammaRemainder B, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hgov : GovGamma B F a) (hirr : ∀ U, ¬ IsRat (F U)) (m : ℕ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ P : Finset ℝ,
      (P.card : ℝ) ≤ K * δ ^ (-(1 / 2 : ℝ)) ∧ ∀ n, ∃ p ∈ P, |fractIter a m n - p| ≤ δ := by
  obtain ⟨c, C, hC, -, h⟩ := hu_finite_clusters B hgov hirr m
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h
  obtain ⟨K, hK⟩ := covering_bound (fractIter a m) c C hC 1 le_rfl N0
    (fun n hn _ => by simpa using hN0 n hn)
  refine ⟨K, fun δ hδ hδ1 => ?_⟩
  obtain ⟨P, hP1, hP2⟩ := hK δ hδ hδ1
  refine ⟨P, ?_, hP2⟩
  have : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
  rwa [this] at hP1

end QPCF.Gamma
