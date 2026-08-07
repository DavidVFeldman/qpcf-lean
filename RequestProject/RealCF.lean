import Mathlib
import RequestProject.Continuants

/-!
# Real continued fractions (§2 of the document)

The Gauss map, complete quotients, and the real continued-fraction lemmas:
Lemma 2.4 (`cq_gt_one`), Lemma 2.5 (fundamental identity, `fund`), and
Lemma 2.6 (error formula, `err_eq`, `err_bound`).

We model the (partial) complete quotients as a total function using Lean's
convention `1/0 = 0`; the predicate `cqDef y M` records that `y_0,…,y_M` are all
genuinely defined (the fractional parts that appear are nonzero).
-/

namespace ConverseGov

open scoped Classical

/-- Complete quotients `y_0, y_1, …` of a real number `y` (Definition 1.1). -/
noncomputable def cq (y : ℝ) : ℕ → ℝ
  | 0 => y
  | (m + 1) => 1 / Int.fract (cq y m)

@[simp] lemma cq_zero (y : ℝ) : cq y 0 = y := rfl
lemma cq_succ (y : ℝ) (m : ℕ) : cq y (m + 1) = 1 / Int.fract (cq y m) := rfl

/-- `y_0, …, y_M` are all defined: the fractional parts encountered are nonzero. -/
def cqDef (y : ℝ) (M : ℕ) : Prop := ∀ j < M, Int.fract (cq y j) ≠ 0

lemma cqDef_mono {y : ℝ} {M M' : ℕ} (h : cqDef y M) (hle : M' ≤ M) : cqDef y M' :=
  fun j hj => h j (lt_of_lt_of_le hj hle)

/-- Partial quotients `PQ_m(y) = ⌊y_m⌋` (Definition 1.1). -/
noncomputable def PQ (y : ℝ) (m : ℕ) : ℤ := ⌊cq y m⌋

/-- The real continuant input associated to `y`: `b_m = PQ_m(y)`. -/
noncomputable def bR (y : ℝ) : ℕ → ℝ := fun m => (PQ y m : ℝ)

/-
**Lemma 2.4.** For `m ≥ 1` (with `y_m` defined), `y_m > 1`.
-/
lemma cq_gt_one {y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hdef : cqDef y m) : 1 < cq y m := by
  rcases m with ( _ | m ) <;> simp_all +decide [ cq_succ ];
  rw [ lt_inv_comm₀ ] <;> norm_num;
  · exact Int.fract_lt_one _;
  · exact lt_of_le_of_ne ( Int.fract_nonneg _ ) ( Ne.symm ( hdef m ( Nat.lt_succ_self m ) ) )

/-- For `m ≥ 1`, the `m`-th partial quotient is at least `1`. -/
lemma PQ_ge_one {y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hdef : cqDef y m) : 1 ≤ PQ y m := by
  have := cq_gt_one hm hdef
  exact Int.le_floor.mpr (by exact_mod_cast le_of_lt this)

/-
**Lemma 2.4 (continued).** The denominators `k_m` are `≥ 1` and `k_{m-1} ≥ 0`.
-/
lemma kC_pos {y : ℝ} {m : ℕ} (hdef : cqDef y m) :
    0 ≤ kP (bR y) m ∧ 1 ≤ kC (bR y) m := by
  induction' m with m ih <;> simp_all +decide [ ConverseGov.kP_succ, ConverseGov.kC_succ, ConverseGov.kP_zero, ConverseGov.kC_zero ];
  -- By definition of $bR$, we know that $bR y (m + 1) \geq 1$.
  have h_bR_ge_one : 1 ≤ bR y (m + 1) := by
    convert PQ_ge_one ( Nat.succ_pos m ) hdef using 1;
    unfold bR; norm_num;
    norm_cast;
  exact ⟨ by linarith [ ih ( cqDef_mono hdef ( Nat.le_succ _ ) ) ], by nlinarith [ ih ( cqDef_mono hdef ( Nat.le_succ _ ) ) ] ⟩

/-
**Lemma 2.5 (Fundamental identity).**
-/
lemma fund {y : ℝ} {m : ℕ} (hdef : cqDef y (m + 1)) :
    y = (cq y (m + 1) * hC (bR y) m + hP (bR y) m) /
        (cq y (m + 1) * kC (bR y) m + kP (bR y) m) := by
  induction' m with m ih generalizing y <;> simp_all +decide [ hP_succ, kP_succ, hC_succ, kC_succ ];
  · simp_all +decide [ bR, cq ];
    unfold PQ; simp +decide [ mul_add, add_mul, mul_comm ] ;
    rw [ mul_left_comm, mul_inv_cancel₀ ( by specialize hdef 0; aesop ), mul_one, Int.fract ] ; ring;
  · convert ih ( show cqDef y ( m + 1 ) from fun j hj => hdef j ( by linarith ) ) using 1;
    rw [ show cq y ( m + 1 + 1 ) = 1 / Int.fract ( cq y ( m + 1 ) ) from rfl, show bR y ( m + 1 ) = ⌊cq y ( m + 1 ) ⌋ from rfl ];
    rw [ show cq y ( m + 1 ) = ⌊cq y ( m + 1 ) ⌋ + Int.fract ( cq y ( m + 1 ) ) by rw [ Int.floor_add_fract ] ] ; ring;
    by_cases h : Int.fract ( cq y ( 1 + m ) ) = 0 <;> simp +decide [ h, mul_assoc, mul_comm ];
    · exact absurd h ( hdef _ ( by linarith ) );
    · field_simp [h]
      ring

/-
The denominator appearing in the fundamental identity is positive.
-/
lemma fund_denom_pos {y : ℝ} {m : ℕ} (hdef : cqDef y (m + 1)) :
    0 < cq y (m + 1) * kC (bR y) m + kP (bR y) m := by
  -- By definition of $cq$, we know that $cq y (m + 1) > 1$.
  have h_cq_gt_one : 1 < cq y (m + 1) := by
    exact cq_gt_one ( Nat.succ_pos _ ) hdef;
  -- By definition of $kC$ and $kP$, we know that $kC (bR y) m ≥ 1$ and $kP (bR y) m ≥ 0$.
  have h_kC_kP_pos : 1 ≤ kC (bR y) m ∧ 0 ≤ kP (bR y) m := by
    exact ⟨ kC_pos ( cqDef_mono hdef ( Nat.le_succ _ ) ) |>.2, kC_pos ( cqDef_mono hdef ( Nat.le_succ _ ) ) |>.1 ⟩;
  nlinarith

/-
**Lemma 2.6 (Error formula, equality).**
-/
lemma err_eq {y : ℝ} {m : ℕ} (hdef : cqDef y (m + 1)) :
    y - hC (bR y) m / kC (bR y) m =
      (-1) ^ m / (kC (bR y) m * (cq y (m + 1) * kC (bR y) m + kP (bR y) m)) := by
  rw [ sub_div', div_eq_div_iff ];
  · have := fund hdef;
    rw [ eq_div_iff ] at this;
    · grind +suggestions;
    · exact ne_of_gt ( fund_denom_pos hdef );
  · linarith [ kC_pos ( hdef := hdef |> cqDef_mono <| Nat.le_succ _ ) ];
  · exact mul_ne_zero ( by linarith [ kC_pos ( cqDef_mono hdef ( Nat.le_succ _ ) ) ] ) ( by linarith [ fund_denom_pos hdef ] );
  · linarith [ kC_pos ( cqDef_mono hdef ( Nat.le_succ _ ) ) ]

/-
**Lemma 2.6 (Error formula, bound).**
-/
lemma err_bound {y : ℝ} {m : ℕ} (hm : 1 ≤ m) (hdef : cqDef y (m + 1)) :
    |y - hC (bR y) m / kC (bR y) m| ≤ 1 / (kC (bR y) m) ^ 2 := by
  rw [ err_eq hdef, abs_div ] ; norm_num [ abs_mul, abs_pow ] ; (
  rw [ ← mul_inv ] ; gcongr ; ring ; (
  exact sq_pos_of_pos ( by linarith [ kC_pos ( show cqDef y m from fun j hj => hdef j ( by linarith ) ) ] ));
  rw [ ← abs_mul ] ; ring_nf at * ; (
  rw [ abs_of_nonneg ] <;> have := kC_pos ( show cqDef y m from cqDef_mono hdef ( by linarith ) ) <;> norm_num at * <;> nlinarith [ show ( 1 : ℝ ) ≤ kC ( bR y ) m from mod_cast this.2, show ( 1 : ℝ ) ≤ cq y ( 1 + m ) from mod_cast cq_gt_one ( by linarith ) ( show cqDef y ( 1 + m ) from hdef ) |> le_of_lt ] ;))

end ConverseGov