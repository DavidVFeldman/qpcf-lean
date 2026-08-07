import Mathlib
import RequestProject.Continuants

/-!
# Polynomial continuants and their degrees (§3 of the document)

The continuants `P_m = h_m(p_0,…,p_m)`, `Q_m = k_m(p_0,…,p_m)` over `A = ℚ[X]`,
their leading-coefficient positivity (part of Lemma 3.3), the degree recursion
(Lemma 3.4), and the fact that the degrees `e_m = deg Q_m` tend to infinity
under hypothesis (H2) (Lemma 3.5 — the only place (H2) is used).

Throughout, `hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff` is the polynomial
translation of the eventual positivity `p_m(n) ≥ 1` from (H1); it is established
from (H1) in `RealBound.lean`.
-/

namespace ConverseGov

open scoped Classical
open Polynomial Finset

variable {p : ℕ → Polynomial ℚ}

/-- `e_m = deg Q_m`, the degree of the `m`-th denominator continuant. -/
noncomputable def edeg (p : ℕ → Polynomial ℚ) (m : ℕ) : ℕ := (kC p m).natDegree

/-
Auxiliary: if `f, g` have positive leading coefficients and `deg g ≤ deg f`,
then `f + g` has positive leading coefficient and the same degree as `f`.
-/
lemma leadingCoeff_add_pos {f g : Polynomial ℚ} (hf : 0 < f.leadingCoeff)
    (hg : 0 < g.leadingCoeff) (hdeg : g.natDegree ≤ f.natDegree) :
    0 < (f + g).leadingCoeff ∧ (f + g).natDegree = f.natDegree := by
  by_cases h : f.natDegree = g.natDegree;
  · rw [ Polynomial.leadingCoeff_add_of_degree_eq ] <;> simp_all +decide;
    · refine' ⟨ add_pos hf hg, _ ⟩;
      refine' le_antisymm _ _;
      · exact le_trans ( Polynomial.natDegree_add_le _ _ ) ( max_le ( by linarith ) ( by linarith ) );
      · refine' Polynomial.le_natDegree_of_ne_zero _;
        simp_all +decide [ Polynomial.leadingCoeff, Polynomial.natDegree ];
        linarith;
    · rw [ Polynomial.degree_eq_natDegree, Polynomial.degree_eq_natDegree ] <;> aesop;
    · positivity;
  · rw [ add_comm, Polynomial.leadingCoeff_add_of_degree_lt ];
    · rw [ Polynomial.natDegree_add_eq_right_of_natDegree_lt ( lt_of_le_of_ne hdeg ( Ne.symm h ) ) ] ; aesop;
    · exact Polynomial.degree_lt_degree ( lt_of_le_of_ne hdeg ( Ne.symm h ) )

/-
**Lemma 3.3 / 3.4 (joint).** `Q_m = k_m(p)` has positive leading coefficient,
and `deg Q_m = ∑_{j=1}^m deg p_j`.
-/
lemma Q_lead_deg (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    0 < (kC p m).leadingCoeff ∧
      (kC p m).natDegree = ∑ j ∈ Finset.Icc 1 m, (p j).natDegree := by
  induction' m using Nat.strong_induction_on with m ih;
  rcases m with ( _ | _ | m ) <;> simp_all +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ];
  · simp_all +decide [ kC_succ, kC_zero, kP_zero ];
  · rw [ kC_succ ];
    convert leadingCoeff_add_pos _ _ _ using 1;
    · rw [ Polynomial.natDegree_mul' ] <;> simp_all +decide [ ne_of_gt ];
      rw [ Finset.sum_Ioc_succ_top ] <;> norm_num ; ring;
    · rw [ Polynomial.leadingCoeff_mul ] ; exact mul_pos ( hlead _ ( by linarith ) ) ( ih _ ( by linarith ) |>.1 );
    · convert ih m ( Nat.le_succ _ ) |>.1 using 1;
    · rw [ Polynomial.natDegree_mul' ] <;> simp_all +decide [ kP_succ ];
      · exact le_add_of_nonneg_of_le ( Nat.zero_le _ ) ( Finset.sum_le_sum_of_subset ( Finset.Ioc_subset_Ioc_right ( Nat.le_succ _ ) ) );
      · exact ⟨ by specialize hlead ( m + 2 ) ( by linarith ) ; aesop_cat, by specialize ih ( m + 1 ) ( by linarith ) ; aesop_cat ⟩

/-- `Q_m` has positive leading coefficient (part of Lemma 3.3). -/
lemma Q_lead_pos (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    0 < (kC p m).leadingCoeff := (Q_lead_deg hlead m).1

/-- The degree recursion closed form (Lemma 3.4). -/
lemma Q_natDegree (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    (kC p m).natDegree = ∑ j ∈ Finset.Icc 1 m, (p j).natDegree := (Q_lead_deg hlead m).2

/-- `Q_m ≠ 0`. -/
lemma Q_ne_zero (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    kC p m ≠ 0 := by
  have := Q_lead_pos hlead m
  intro h
  rw [h] at this
  simp at this

/-
The degree sequence `e_m` is monotone (Lemma 3.4).
-/
lemma Q_natDegree_mono (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) :
    Monotone (fun m => (kC p m).natDegree) := by
  refine' monotone_nat_of_le_succ fun m => _;
  rw [ Q_natDegree hlead m, Q_natDegree hlead ( m + 1 ) ];
  exact Finset.sum_le_sum_of_subset ( Finset.Icc_subset_Icc_right ( Nat.le_succ _ ) )

/-
**Lemma 3.5 (Degrees tend to infinity).** Under (H2).
-/
lemma deg_to_infty (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff)
    (hH2 : {m : ℕ | 1 ≤ (p m).natDegree}.Infinite) :
    Filter.Tendsto (fun m => (kC p m).natDegree) Filter.atTop Filter.atTop := by
  rw [ Filter.tendsto_atTop_atTop ];
  intro b
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T.card = b ∧ ∀ t ∈ T, 1 ≤ (p t).natDegree ∧ t ≥ 1 := by
    have := hH2.diff ( Set.finite_le_nat 0 );
    exact Exists.elim ( this.exists_subset_card_eq b ) fun T hT => ⟨ T, hT.2, fun t ht => ⟨ hT.1 ht |>.1, Nat.pos_of_ne_zero fun h => hT.1 ht |>.2 <| by aesop ⟩ ⟩;
  refine' ⟨ T.sup id + 1, fun n hn => _ ⟩;
  rw [ Q_natDegree hlead ];
  exact hT.1 ▸ le_trans ( by simpa [ hT.1 ] using Finset.sum_le_sum fun x hx => hT.2 x hx |>.1 ) ( Finset.sum_le_sum_of_subset_of_nonneg ( show T ⊆ Finset.Icc 1 n from fun x hx => Finset.mem_Icc.mpr ⟨ hT.2 x hx |>.2, le_trans ( Finset.le_sup ( f := id ) hx ) ( Nat.le_of_succ_le hn ) ⟩ ) fun _ _ _ => Nat.zero_le _ )

end ConverseGov