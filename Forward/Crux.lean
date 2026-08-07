import Mathlib
import RequestProject.QPCF.FormalStabilityFull

/-!
# Proposition 4.1 — finite-order stability (the analytic crux)

This file establishes the *one genuinely new analytic input* of the general-family
forward direction (see `forward_general_family.tex`, §4): the conclusion of the
single-series stability theorem `full_stability_i` (and its floor form
`full_stability_i_floor`) at budget `K` already holds under governance **only to
order `K`**, i.e. under `GovernsUpTo K L a` in place of the full `Governs L a`.

## Why this is true (proof obligation of the spec, discharged by reading the proof)

Inspecting `RequestProject/QPCF/FormalStabilityFull.lean`, the governance hypothesis
`hgov : Governs L a` is used in **exactly one place**, inside
`full_stability_i_floor`, and there only at order `(K : ℤ)`:

```
obtain ⟨ C, hC ⟩ := hgov ( K : ℤ );
```

producing the base approximation `|a n - pval L K n| ≤ C0 / n ^ (q 0)` (using
`q 0 ≤ K + 1`).  Every subsequent step (`real_tracks_formal`, `floor_stability`,
`int_fract_pval_gaussIter`, `pval_gaussIter_split`) is phrased purely in terms of the
formal series `L` up to order `K` and carries error terms `O(n^{-q m})` with
`q m ≤ K + 1`; none of them consults `hgov` again.  Hence the governance hypothesis
is needed only at order `K`, i.e. at order `≤ K`, and **no raise of `K` is required**.

The finite-order forms below are therefore obtained by literally re-running the
existing proofs with `hgov (K : ℤ)` replaced by `hgu (K : ℤ) le_rfl`.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-- **Finite-order Poincaré governance (Definition 3.1, truncated).**
`GovernsUpTo K f a` asks that the governance bound of `Governs` hold only for orders
`N ≤ K`: for every `N ≤ K`, `aₙ - ∑_{k ≤ N} f_k n^{-k} = O(n^{-(N+1)})`.

This is strictly weaker than `Governs f a` (which is the same for *all* `N`); the
reduction of the general-family forward produces exactly this finite-order governance
on each residue class (spec Lemma 3.2). -/
def GovernsUpTo (K : ℤ) (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, N ≤ K → BigOpow (fun n => a n - pval f N n) (-(N + 1))

/-- Full governance implies finite-order governance to every order. -/
theorem Governs.governsUpTo {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) (K : ℤ) :
    GovernsUpTo K f a := fun N _ => h N

/-- **Proposition 4.1 (floor form).**  `full_stability_i_floor` with the governance
hypothesis weakened to `GovernsUpTo (K : ℤ) L a` (governance only to order `K`).

The proof is identical to `full_stability_i_floor` except that the base
approximation is drawn from `hgu (K : ℤ) le_rfl` instead of `hgov (K : ℤ)`. -/
theorem full_stability_i_floor_finite (a : ℕ → ℝ) (L : ℚ⸨X⸩)
    (D K : ℕ) (hgu : GovernsUpTo (K : ℤ) L a)
    (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = (⌊pval (gaussIter m L) (K : ℤ) n⌋ : ℝ) := by
  intros m hm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter m (a n) - pval (gaussIter m L) (K : ℤ) n| ≤ C / (n : ℝ) ^ (q m) := by
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ n : ℕ in atTop, |a n - pval L (K : ℤ) n| ≤ C0 / (n : ℝ) ^ (q 0) := by
      obtain ⟨ C, hC ⟩ := hgu ( K : ℤ ) le_rfl;
      refine' ⟨ Max.max C 0, le_max_right _ _, _ ⟩;
      filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' ; refine le_trans hn ?_ ; norm_cast ; norm_num [ hn'.ne' ];
      exact mul_le_mul ( le_max_left _ _ ) ( inv_anti₀ ( by positivity ) ( mod_cast Nat.pow_le_pow_right hn' hq0 ) ) ( by positivity ) ( by positivity );
    apply QPCF.real_tracks_formal;
    any_goals tauto;
    exact fun m hm => hnondeg m hm.le;
  have := QPCF.pval_dist_int L m ( K : ℤ ) c hc ( M m ) ( by tauto ) ( by tauto );
  filter_upwards [ this, hC.2, Filter.eventually_gt_atTop 0, QPCF.floor_stability ( fun n => realGaussIter m ( a n ) ) ( fun n => pval ( gaussIter m L ) ( K : ℤ ) n ) ( q m ) ( M m ) c C hc ( by linarith [ hq m hm ] ) hC.2 this ] with n hn hn' hn'' hn''';
  convert congr_arg Int.cast hn''' using 1

/-- **Proposition 4.1 (literal form).**  `full_stability_i` with the governance
hypothesis weakened to `GovernsUpTo (K : ℤ) L a`.

The proof is identical to `full_stability_i` except that it invokes the finite-order
floor form `full_stability_i_floor_finite`. -/
theorem full_stability_i_finite (a : ℕ → ℝ) (L : ℚ⸨X⸩)
    (D K : ℕ) (hgu : GovernsUpTo (K : ℤ) L a)
    (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = pval (formalPartialQuotient m L) (K : ℤ) n := by
  intro m hm;
  have := full_stability_i_floor_finite a L D K hgu M s q c hc hq0 hne hs hsK hs1 hq hqstep hqK ‹_› ‹_› m hm;
  filter_upwards [ this, int_fract_pval_gaussIter L m K c hc ( M m ) ( by
    grind +extAll ) ( by
    exact hnondeg m hm ) ] with n hn hn';
  rw [ hn, Int.fract ] at *;
  linarith! [ pval_gaussIter_split L m K n ]

end QPCF
