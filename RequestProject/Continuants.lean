import Mathlib

/-!
# Continuants (§2 of the document)

Generic continuants over a commutative ring `A`, defined by the explicit recurrence
(2.1).  We prove Lemma 2.2 (determinant identity) and the naturality lemma
(Lemma "natural") once, generically, so they serve both `A = ℝ` and `A = ℚ[X]`.

The state at index `m` is the 4-tuple `(h_{m-1}, h_m, k_{m-1}, k_m)`.
-/

namespace ConverseGov

open scoped Classical

variable {A : Type*} [CommRing A]

/-- The continuant state at index `m`, packaged as `(h_{m-1}, h_m, k_{m-1}, k_m)`. -/
def contPair (b : ℕ → A) : ℕ → A × A × A × A
  | 0 => (1, b 0, 0, 1)
  | (m + 1) =>
      let p := contPair b m
      (p.2.1, b (m + 1) * p.2.1 + p.1, p.2.2.2, b (m + 1) * p.2.2.2 + p.2.2.1)

/-- `h_m`, the numerator continuant. -/
def hC (b : ℕ → A) (m : ℕ) : A := (contPair b m).2.1
/-- `h_{m-1}`. -/
def hP (b : ℕ → A) (m : ℕ) : A := (contPair b m).1
/-- `k_m`, the denominator continuant. -/
def kC (b : ℕ → A) (m : ℕ) : A := (contPair b m).2.2.2
/-- `k_{m-1}`. -/
def kP (b : ℕ → A) (m : ℕ) : A := (contPair b m).2.2.1

@[simp] lemma hP_zero (b : ℕ → A) : hP b 0 = 1 := rfl
@[simp] lemma hC_zero (b : ℕ → A) : hC b 0 = b 0 := rfl
@[simp] lemma kP_zero (b : ℕ → A) : kP b 0 = 0 := rfl
@[simp] lemma kC_zero (b : ℕ → A) : kC b 0 = 1 := rfl

lemma hP_succ (b : ℕ → A) (m : ℕ) : hP b (m + 1) = hC b m := rfl
lemma kP_succ (b : ℕ → A) (m : ℕ) : kP b (m + 1) = kC b m := rfl

lemma hC_succ (b : ℕ → A) (m : ℕ) :
    hC b (m + 1) = b (m + 1) * hC b m + hP b m := rfl
lemma kC_succ (b : ℕ → A) (m : ℕ) :
    kC b (m + 1) = b (m + 1) * kC b m + kP b m := rfl

/-
**Lemma 2.2 (Determinant identity).** `h_m k_{m-1} - h_{m-1} k_m = (-1)^{m+1}`.
-/
lemma det_identity (b : ℕ → A) (m : ℕ) :
    hC b m * kP b m - hP b m * kC b m = (-1) ^ (m + 1) := by
  induction' m with m ih <;> simp_all +decide [ pow_succ' ];
  grind +suggestions

/-
**Naturality (Lemma "natural").** A ring homomorphism commutes with the
continuant state.
-/
lemma contPair_natural {B : Type*} [CommRing B] (φ : A →+* B) (b : ℕ → A) (m : ℕ) :
    contPair (fun j => φ (b j)) m =
      (φ (contPair b m).1, φ (contPair b m).2.1, φ (contPair b m).2.2.1,
        φ (contPair b m).2.2.2) := by
  induction m <;> simp_all +decide [ contPair ]

lemma hC_natural {B : Type*} [CommRing B] (φ : A →+* B) (b : ℕ → A) (m : ℕ) :
    φ (hC b m) = hC (fun j => φ (b j)) m := by
  simp [hC, contPair_natural φ b m]

lemma kC_natural {B : Type*} [CommRing B] (φ : A →+* B) (b : ℕ → A) (m : ℕ) :
    φ (kC b m) = kC (fun j => φ (b j)) m := by
  simp [kC, contPair_natural φ b m]

/-- The continuant state at `m` depends only on `b 0, …, b m`. -/
lemma contPair_congr {b b' : ℕ → A} {m : ℕ} (h : ∀ j ≤ m, b j = b' j) :
    contPair b m = contPair b' m := by
  induction m with
  | zero => simp [contPair, h 0 (le_refl 0)]
  | succ k ih =>
      have hk : ∀ j ≤ k, b j = b' j := fun j hj => h j (Nat.le_succ_of_le hj)
      simp only [contPair, ih hk, h (k+1) (le_refl _)]

lemma hC_congr {b b' : ℕ → A} {m : ℕ} (h : ∀ j ≤ m, b j = b' j) : hC b m = hC b' m := by
  simp [hC, contPair_congr h]

lemma kC_congr {b b' : ℕ → A} {m : ℕ} (h : ∀ j ≤ m, b j = b' j) : kC b m = kC b' m := by
  simp [kC, contPair_congr h]

end ConverseGov