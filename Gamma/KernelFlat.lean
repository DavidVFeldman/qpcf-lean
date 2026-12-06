import Gamma.Main

/-! # The kernel of `Phi_gamma` is the flat (negligible) sequences, for every `B`

For an arbitrary governing structure `B`, a continuously governed sequence is
sent to `0` by `Phi_gamma B` exactly when it is negligible (`n ^ k * a n → 0`
for every `k`).  This identifies the kernel in `theorem_gamma` for every `B`,
and in particular in the profinite case `B = EP`.

Proof.  (⇐) A negligible sequence is `O(n ^ (-(N+1)))` eventually, hence on a
cofinite member of `B`, which every free ultrafilter contains.
(⇒) Governance by `0` gives, at each regime `U`, a member `S_U ∈ U` of `B` on
which `|a n| ≤ C_U n ^ (-(N+1))`.  The basic clopen sets of the `S_U` cover the
compact remainder; a finite subcover has cofinite union
(`cofinite_union_of_basicClopen_cover`), and the largest of the finitely many
constants bounds `|a n|` there.
-/

namespace QPCF.Gamma

open Filter Topology Set
open scoped BigOperators LaurentSeries

set_option autoImplicit false

variable (B : GoverningStructure)

/-- A negligible sequence is governed by the zero family. -/
theorem govGamma_zero_of_negligible {a : ℕ → ℝ} (ha : QPCF.Negligible a) :
    GovGamma B 0 a := by
  intro U N
  obtain ⟨C, hC⟩ := QPCF.negligible_iff_bigOpow.mp ha (N + 1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
  have hcof : ({n : ℕ | M ≤ n} : Set ℕ)ᶜ.Finite := by
    refine (Set.finite_lt_nat M).subset ?_
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hn
    exact hn
  refine ⟨C, ⟨{n : ℕ | M ≤ n}, cofinite_mem B hcof⟩, U.2 _ hcof, ?_⟩
  intro n hn _
  have h := hM n hn
  simpa [QPCF.pval_zero, neg_add_eq_sub] using h

/-- A sequence governed by the zero family is negligible. -/
theorem negligible_of_govGamma_zero {a : ℕ → ℝ} (h : GovGamma B 0 a) :
    QPCF.Negligible a := by
  rw [QPCF.negligible_iff_bigOpow]
  intro k
  -- governance by `0` at cutoff `N = k - 1`
  have hU : ∀ U : gammaRemainder B, ∃ C : ℝ, ∃ S : BSet B, U.1.Mem S ∧
      ∀ n ∈ S.1, 1 ≤ n → |a n| ≤ C * (n : ℝ) ^ (-k) := by
    intro U
    obtain ⟨C, S, hS, hb⟩ := h U (k - 1)
    refine ⟨C, S, hS, fun n hn h1 => ?_⟩
    have := hb n hn h1
    simpa [QPCF.pval_zero] using this
  choose C S hS hb using hU
  -- the basic clopen sets cover the compact remainder
  have hopen : ∀ U : gammaRemainder B, IsOpen (basicClopen B (S U)) :=
    fun U => (basicClopen_isClopen B (S U)).isOpen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U => basicClopen B (S U)) hopen
    (fun U _ => Set.mem_iUnion.mpr ⟨U, hS U⟩)
  have hcof := cofinite_union_of_basicClopen_cover B t S ht
  -- a common constant
  refine ⟨∑ U ∈ t, |C U|, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, n ∈ ⋃ U ∈ t, (S U).1 := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.eventually_cofinite.mpr hcof
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1
  obtain ⟨U, hUt, hnU⟩ := Set.mem_iUnion₂.mp hn
  have hb' := hb U n hnU h1
  have hpow : 0 ≤ (n : ℝ) ^ (-k) := zpow_nonneg (Nat.cast_nonneg n) _
  have hCU : C U ≤ ∑ V ∈ t, |C V| := by
    calc C U ≤ |C U| := le_abs_self _
      _ ≤ ∑ V ∈ t, |C V| :=
        Finset.single_le_sum (f := fun V => |C V|) (fun V _ => abs_nonneg _) hUt
  calc |a n| ≤ C U * (n : ℝ) ^ (-k) := hb'
    _ ≤ (∑ V ∈ t, |C V|) * (n : ℝ) ^ (-k) := mul_le_mul_of_nonneg_right hCU hpow

/-- **Kernel = flat, for every governing structure.**  A continuously
governed sequence lies in the kernel of `Phi_gamma B` exactly when it is
negligible. -/
theorem Phi_gamma_eq_zero_iff (x : SgovGammaSubring B) :
    Phi_gamma B x = 0 ↔ QPCF.Negligible x.1 := by
  rw [Phi_gamma_apply, gammaFamily_eq_iff B]
  exact ⟨negligible_of_govGamma_zero B, govGamma_zero_of_negligible B⟩

/-- The kernel in `theorem_gamma`, described for every `B`. -/
theorem SGammaPhi_ker_eq (x : SGammaSubring B) :
    x ∈ RingHom.ker (SGammaPhi B) ↔ QPCF.Negligible x.1 := by
  rw [RingHom.mem_ker]
  exact Phi_gamma_eq_zero_iff B (SGammaSubring_equiv_SgovGammaSubring B x)

/-- The profinite instance: `B = EP`. -/
theorem SGammaPhi_EP_ker_eq (x : SGammaSubring EP) :
    x ∈ RingHom.ker (SGammaPhi EP) ↔ QPCF.Negligible x.1 :=
  SGammaPhi_ker_eq EP x

end QPCF.Gamma
