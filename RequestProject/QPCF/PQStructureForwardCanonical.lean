import RequestProject.QPCF.PQStructureAllResidues

/-!
# The canonical forward statement (corrected Definition 3.2, all residues)

This file merges the two orthogonal forward strengthenings already in the sorry-free
build into a single canonical statement:

* `realPQ_floor_isQuasiPoly_of_governs` (`PQStructureAllResidues.lean`) — **all** residues,
  one modulus, at each fixed depth, but only in `IsQuasiPoly` floor form;
* `realPQ_corrected_def_3_2_forward` (`PQStructure.lean`) — the exact per-class `ℚ[X]`
  partial-quotient polynomial together with integrality and the √2-excluding
  degree-growth clause (C), but on a **single** adapted class.

The result `realPQ_forward_corrected_allResidues` records both at once: for `a` governed by
an irrational `L` (covering every flagship example — `R_N`, `cos(1/n)`, `((n+1)/n)^α`),
at every depth and on **every** residue class the depth-`m` real partial quotient is
eventually **exactly** a genuine per-class polynomial `p m r ∈ ℚ[X]`, each integer-valued
on its class, with condition (C) holding along every coherent residue thread.

This is the canonical *forward* image landing in the corrected Definition 3.2 space, at
all residues.  It is strictly the forward direction (governance ⟹ partial-quotient
structure) for a single irrational `L`; it is independent of, and must not be conflated
with, the converse bridge obligations (P4/P5 in `MainTheoremBridge.lean`).

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-
**Canonical forward result — corrected Definition 3.2, all residues.**
For `a` governed by an irrational `L`, there is a modulus schedule `D` and a
per-residue-class family of polynomials `p m : ZMod (D m) → ℚ[X]` such that:

* **(A) exact, all residues** — on every class `r (mod D m)` the depth-`m` partial
  quotient is eventually `(p m r).eval n` (not merely a quasi-polynomial floor);
* **(integrality)** — each `p m r` is integer-valued on its class;
* **(C) degree growth** — along every coherent residue thread `β` (i.e. `β.Ds = D`) the
  degrees `∑_{j≤M} deg (p j (β.b j))` grow without bound (the √2-excluding clause).

The `IsQuasiPoly` shadow of (A) at a fixed depth is
`realPQ_floor_isQuasiPoly_of_governs`; this statement additionally records exactness,
integrality, and (C) uniformly over residues.
-/
theorem realPQ_forward_corrected_allResidues
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) :
    ∃ (D : ℕ → ℕ) (p : ∀ m, ZMod (D m) → Polynomial ℚ),
      (∀ m, 0 < D m) ∧
      (∀ m, D m ∣ D (m + 1)) ∧
      -- (A) exact per-class polynomial equality, at ALL residues:
      (∀ m (r : ZMod (D m)), ∀ᶠ n : ℕ in atTop,
          ((n : ℕ) : ZMod (D m)) = r →
            realPQ m (a n) = (((p m r).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) ∧
      -- (integrality) each per-class polynomial is integer-valued on its class:
      (∀ m (r : ZMod (D m)) (n : ℕ), 1 ≤ n → ((n : ℕ) : ZMod (D m)) = r →
          ∃ z : ℤ, (p m r).eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
      -- (C) degree growth along every coherent thread (β.Ds = D):
      (∀ β : BranchDatum L, (∀ m, β.Ds m = D m) → ∀ B : ℕ, ∃ M : ℕ,
          B ≤ ∑ j ∈ Finset.range (M + 1),
                (p j (((β.b j : ℕ) : ZMod (D j)))).natDegree) := by
  use allResModulus L, fun m r => bfloorPoly ( allResTower L m r.val ) ( allResModulus L m ) r.val; simp_all +decide [ allResModulus_pos ] ;
  refine' ⟨ allResModulus_dvd_succ L, _, _, _ ⟩;
  · intro m r
    have hstab := (allResBranch L r.val).per_residue_stability hL a hgov m m le_rfl
    simp [allResBranch_Ds, allResBranch_b, allResBranch_tower] at hstab;
    obtain ⟨ N, hN ⟩ := hstab; use N; intro n hn hn'; specialize hN n hn; simp_all +decide [ allResThread, Nat.ModEq ] ;
    convert hN _ using 1;
    · rw [ Nat.mod_eq_of_lt ( show r.val < allResModulus L m from _ ) ];
      · rw [ bfloorVal_eq_bfloorPoly_eval ];
      · convert r.val_lt;
        exact ⟨ ne_of_gt ( allResModulus_pos L m ) ⟩;
    · rw [ ← ZMod.natCast_eq_natCast_iff' ] ; aesop;
  · intro m r n hn hr; have := bfloorVal_intVal ( allResTower_isFloorPeriod L m r.val ) r.val hn; simp_all +decide [ bfloorVal_eq_bfloorPoly_eval ] ;
    haveI : NeZero ( allResModulus L m ) := ⟨ ne_of_gt ( allResModulus_pos L m ) ⟩ ; simp_all +decide [ ← ZMod.natCast_eq_natCast_iff ] ;
  · intro β hβ B
    obtain ⟨M, hM⟩ := branch_degree_growth hL β B
    use M
    have h_sum : ∑ j ∈ Finset.range (M + 1), (bfloorPoly (allResTower L j (β.b j % allResModulus L j)) (allResModulus L j) (β.b j % allResModulus L j)).natDegree = ∑ j ∈ Finset.range (M + 1), (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).natDegree := by
      apply Finset.sum_congr rfl
      intro j hj
      have h_eq : β.tower j = allResTower L j (β.b j % allResModulus L j) := by
        induction' j with j ih;
        · simp +decide [ BranchDatum.tower, allResTower ];
          simp +decide [ btower, allResData ];
        · convert congr_arg ( fun x => bgauss x ( allResModulus L j ) ( β.b j % allResModulus L j ) ) ( ih ( Finset.mem_range.mpr ( Nat.lt_of_succ_lt ( Finset.mem_range.mp hj ) ) ) ) using 1;
          · rw [ ← hβ ];
            convert congr_arg ( fun x => bgauss x ( β.Ds j ) ( β.b j ) ) ( show β.tower j = β.tower j from rfl ) using 1;
            unfold bgauss; simp +decide [ bfract ] ;
            unfold bconst bcorr; simp +decide ;
            unfold bconst; simp +decide ;
            norm_cast;
          · rw [ allResTower_succ ];
            rw [ Nat.mod_mod_of_dvd _ ( allResModulus_dvd_succ L j ) ];
            rw [ show β.b ( j + 1 ) % allResModulus L j = β.b j % allResModulus L j from ?_ ];
            exact β.hcoh j |> fun h => by simpa [ hβ ] using h;
      simp [h_eq, hβ];
      unfold bfloorPoly; simp +decide [ bconst, bcorr ] ;
      convert rfl
    rw [h_sum] at *; exact hM;

/-- The `IsQuasiPoly` corollary (fixed depth) is the existing all-residues theorem;
recorded here so the canonical statement and its quasi-polynomial shadow sit together. -/
theorem realPQ_forward_isQuasiPoly
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) (m : ℕ) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧ (∀ᶠ n : ℕ in atTop, ⌊realPQ m (a n)⌋ = g n) :=
  realPQ_floor_isQuasiPoly_of_governs hL a hgov m

end QPCF