import Mathlib
import RequestProject.ConverseBridge
import Forward.Reduction

/-!
# Lemma 3.2 — per-class finite-order governance by a single series

Combining `GovC F a` with the finite-order local constancy of Lemma 2.1
(`finite_order_local_constancy`), on each residue class `n ≡ r (mod D)` the moving
family `F(ofNat n)` may be replaced by the fixed series `L r`, to order `K`.
Reindexing the class by `j ↦ D·j + r` turns it into all of `ℕ`, and the sequence
`b^r_j := a (D·j + r)` is governed by `L r` **to order `K`** in the sense of the
paper's Lemma 3.2 — with the Poincaré value still evaluated at the moving point
`D·j + r` (the affine substitution `n = D·j + r` is deferred, exactly as in the spec).

See `forward_general_family.tex`, §3 (Lemma 3.2).

This file imports `RequestProject.ConverseBridge` (the converse chain) as a dependency,
which provides `pval_congr` and the target structure `CorrectedDef32`.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-
**Lemma 3.2 (per-class finite-order governance, reindexed form).**
Assume `GovC F a` and the local-constancy data `(D, L)` of Lemma 2.1 for order `K`
(`hlc`).  Fix a residue `r < D`.  Then the reindexed sequence `j ↦ a (D·j + r)` is
governed by the fixed series `L r` to order `K`: for every `N ≤ K`,
`a (D·j + r) − pval (L r) N (D·j + r) = O(j^{-(N+1)})`.

The Poincaré value is evaluated at the moving point `D·j + r`; converting it to a
value in the reindexed variable `j` (the affine substitution `n = D·j + r`) is the
step deferred to Case A.
-/
theorem per_class_governsUpTo (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (K : ℤ) (D : ℕ) (hD : 1 ≤ D) (L : ℕ → ℚ⸨X⸩)
    (hlc : ∀ (n : ℕ) (k : ℤ), k ≤ K →
      (F (ZHat.ofNat n)).coeff k = (L (n % D)).coeff k)
    (r : ℕ) (hr : r < D) :
    ∀ N : ℤ, N ≤ K →
      BigOpow (fun j => a (D * j + r) - pval (L r) N (D * j + r)) (-(N + 1)) := by
  intro N hNK
  obtain ⟨C, hC⟩ := hgov N
  use |C| * max 1 ((D + r : ℝ) ^ (Int.toNat (-(N + 1))) )
  have h_eventually : ∀ᶠ j in atTop, |a (D * j + r) - pval (L r) N (D * j + r)| ≤ |C| * (D * j + r : ℝ) ^ (-(N + 1)) := by
    have h_eventually : ∀ᶠ j in atTop, |a (D * j + r) - pval (F (ZHat.ofNat (D * j + r))) N (D * j + r)| ≤ |C| * (D * j + r : ℝ) ^ (-(N + 1)) := by
      rw [ Filter.eventually_atTop ] at *;
      obtain ⟨ M, hM ⟩ := hC; use M; intros b hb; specialize hM ( D * b + r ) ( by nlinarith ) ; simp_all +decide ;
      exact hM.trans ( mul_le_mul_of_nonneg_right ( le_abs_self _ ) ( by positivity ) );
    convert h_eventually using 3;
    rw [ pval_congr ];
    intro k hk; specialize hlc ( D * ‹_› + r ) k ( by linarith ) ; simp_all +decide [ Nat.add_mod, Nat.mod_eq_of_lt hr ] ;
  have h_eventually : ∀ᶠ j in atTop, (D * j + r : ℝ) ^ (-(N + 1)) ≤ max 1 ((D + r : ℝ) ^ (Int.toNat (-(N + 1)))) * (j : ℝ) ^ (-(N + 1)) := by
    rcases Int.eq_nat_or_neg ( - ( N + 1 ) ) with ⟨ k, hk | hk ⟩ <;> simp_all +decide [ zpow_neg ];
    · use 1;
      intro b hb
      have : (D * b + r : ℝ) ≤ (D + r) * b := by
        nlinarith [ show ( r : ℝ ) + 1 ≤ D by norm_cast ];
      exact le_trans ( pow_le_pow_left₀ ( by positivity ) this _ ) ( by rw [ mul_pow ] ; exact mul_le_mul_of_nonneg_right ( le_max_of_le_right <| by norm_num ) <| by positivity );
    · exact ⟨ 1, fun x hx => inv_anti₀ ( by positivity ) ( by gcongr ; nlinarith [ show ( D : ℝ ) ≥ 1 by norm_cast, show ( r : ℝ ) ≥ 0 by positivity ] ) ⟩;
  filter_upwards [ ‹∀ᶠ j : ℕ in atTop, |a ( D * j + r ) - pval ( L r ) N ( D * j + r )| ≤ |C| * ( D * j + r : ℝ ) ^ ( - ( N + 1 ) ) ›, h_eventually.natCast_atTop ] with j hj₁ hj₂ using le_trans hj₁ <| by simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left hj₂ <| abs_nonneg _;

/-- **Lemma 3.2 (per-class finite-order governance, on-class form).**
The same content as `per_class_governsUpTo`, but expressed with the Poincaré value at
the *same* point `n` (no reindexing), as an on-class `BigOpowOn` bound.  This is the
form consumed by the project's class-restricted keystone
`formal_stability_i_governs_on` (which only ever uses governance at a single order),
so it is the practical bridge from `GovC` to the per-residue stability machinery: on
the class `{n | n % D = r}`, the sequence `a` is governed by the fixed series `L r`
to every order `N ≤ K`. -/
theorem per_class_governsUpTo_on (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (K : ℤ) (D : ℕ) (L : ℕ → ℚ⸨X⸩)
    (hlc : ∀ (n : ℕ) (k : ℤ), k ≤ K →
      (F (ZHat.ofNat n)).coeff k = (L (n % D)).coeff k)
    (r : ℕ) :
    ∀ N : ℤ, N ≤ K →
      BigOpowOn {n : ℕ | n % D = r} (fun n => a n - pval (L r) N n) (-(N + 1)) := by
  intro N hNK
  obtain ⟨C, hC⟩ := hgov N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn hnS
  have hpv : pval (F (ZHat.ofNat n)) N n = pval (L r) N n := by
    rw [pval_congr]
    intro k hk
    have := hlc n k (le_trans hk hNK)
    simpa [Set.mem_setOf_eq.mp hnS] using this
  rw [← hpv]; exact hn

end QPCF