import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.FormalGaussMap
import RequestProject.QPCF.FormalContinuedFraction

/-!
# The convergents recurrence for (formal) continued fractions

This file develops the **convergents recurrence** of a continued fraction, first
abstractly over an arbitrary field `K` for any sequence of partial quotients
`a : ℕ → K`, and then specializes it to the **formal continued fraction** of
Construction 2.5 on `Q((t))` (with partial quotients `af_m = ⌊G^m f⌋` and complete
quotients `x_m = G^m f`).

Following the standard indexing, `contNum a k` and `contDen a k` store the *shifted*
continuants `P_{k-1}` and `Q_{k-1}`:

* `contNum a 0 = 1 = P_{-1}`, `contNum a 1 = a 0 = P_0`,
  `contNum a (n+2) = a (n+1) * contNum a (n+1) + contNum a n` (`= P_{n+1}`);
* `contDen a 0 = 0 = Q_{-1}`, `contDen a 1 = 1 = Q_0`,
  `contDen a (n+2) = a (n+1) * contDen a (n+1) + contDen a n` (`= Q_{n+1}`).

Main results:

* `cont_det` — the **determinant identity**
  `P_{k-1} Q_k − P_k Q_{k-1} = (-1)^k`, i.e.
  `contNum a k * contDen a (k+1) − contNum a (k+1) * contDen a k = (-1)^k`.
* `cont_value` — the **complete-quotient / value relation**: if `x j = a j + (x (j+1))⁻¹`
  for all `j ≤ k` (the continued-fraction step relation) and the tails are nonzero, then
  `x 0 * (contDen a (k+1) * x (k+1) + contDen a k) = contNum a (k+1) * x (k+1) + contNum a k`,
  the un-divided form of `x₀ = (P_k x_{k+1} + P_{k-1}) / (Q_k x_{k+1} + Q_{k-1})`.
* `formal_gaussIter_step` — for the formal continued fraction, the step relation
  `G^j f = ⌊G^j f⌋ + (G^{j+1} f)⁻¹` holds whenever `{G^j f} ≠ 0`.
* `formal_cont_value` — the value relation specialized to the formal continued fraction:
  `f * (contDen af (k+1) * G^{k+1} f + contDen af k) = contNum af (k+1) * G^{k+1} f + contNum af k`
  whenever the continued fraction has not terminated by depth `k`.
-/

namespace QPCF

open HahnSeries GaussStructure

section Abstract

variable {K : Type*} [Field K]

/-- Shifted numerator continuant: `contNum a k = P_{k-1}` where
`P_{-1} = 1`, `P_0 = a₀`, `P_{n+1} = a_{n+1} P_n + P_{n-1}`. -/
noncomputable def contNum (a : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => a 0
  | (n + 2) => a (n + 1) * contNum a (n + 1) + contNum a n

/-- Shifted denominator continuant: `contDen a k = Q_{k-1}` where
`Q_{-1} = 0`, `Q_0 = 1`, `Q_{n+1} = a_{n+1} Q_n + Q_{n-1}`. -/
noncomputable def contDen (a : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | (n + 2) => a (n + 1) * contDen a (n + 1) + contDen a n

@[simp] theorem contNum_zero (a : ℕ → K) : contNum a 0 = 1 := rfl
@[simp] theorem contNum_one (a : ℕ → K) : contNum a 1 = a 0 := rfl
@[simp] theorem contDen_zero (a : ℕ → K) : contDen a 0 = 0 := rfl
@[simp] theorem contDen_one (a : ℕ → K) : contDen a 1 = 1 := rfl

theorem contNum_succ2 (a : ℕ → K) (n : ℕ) :
    contNum a (n + 2) = a (n + 1) * contNum a (n + 1) + contNum a n := rfl

theorem contDen_succ2 (a : ℕ → K) (n : ℕ) :
    contDen a (n + 2) = a (n + 1) * contDen a (n + 1) + contDen a n := rfl

/-- **Determinant identity** for the continuants:
`contNum a k * contDen a (k+1) − contNum a (k+1) * contDen a k = (-1)^k`. -/
theorem cont_det (a : ℕ → K) (k : ℕ) :
    contNum a k * contDen a (k + 1) - contNum a (k + 1) * contDen a k = (-1) ^ k := by
  induction k with
  | zero => simp [contNum, contDen]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, contNum_succ2, contDen_succ2]
    ring_nf
    ring_nf at ih
    linear_combination -ih

/-- **Consecutive-convergent difference** (the algebraic core of Theorem 3.6(ii)).  The
`n`-th and `(n-1)`-th convergents `C_n = P_n/Q_n` and `C_{n-1} = P_{n-1}/Q_{n-1}` differ by
`C_n - C_{n-1} = (-1)^{n+1} / (Q_n Q_{n-1})`.  With the shifted indexing this reads
`contNum a (n+1)/contDen a (n+1) - contNum a n/contDen a n = (-1)^{n+1}/(contDen a (n+1) * contDen a n)`. -/
theorem conv_sub (a : ℕ → K) (n : ℕ)
    (h1 : contDen a (n + 1) ≠ 0) (h0 : contDen a n ≠ 0) :
    contNum a (n + 1) / contDen a (n + 1) - contNum a n / contDen a n
      = (-1) ^ (n + 1) / (contDen a (n + 1) * contDen a n) := by
  rw [div_sub_div _ _ h1 h0]
  congr 1
  have := cont_det a n
  rw [pow_succ]
  linear_combination -this

/-- **Value / complete-quotient relation** (un-divided form).  If `x` satisfies the
continued-fraction step relation `x j = a j + (x (j+1))⁻¹` for all `j ≤ k` and the tails
`x j` are nonzero for `j ≤ k+1`, then
`x 0 · (Q_k x_{k+1} + Q_{k-1}) = P_k x_{k+1} + P_{k-1}`. -/
theorem cont_value (a x : ℕ → K) (k : ℕ)
    (hrec : ∀ j ≤ k, x j = a j + (x (j + 1))⁻¹)
    (hx : ∀ j ≤ k + 1, x j ≠ 0) :
    x 0 * (contDen a (k + 1) * x (k + 1) + contDen a k)
      = contNum a (k + 1) * x (k + 1) + contNum a k := by
  induction k with
  | zero =>
    have h0 := hrec 0 (le_refl 0)
    have hx1 : x 1 ≠ 0 := hx 1 (by norm_num)
    simp only [Nat.zero_add, contDen_one, contDen_zero, contNum_one, contNum_zero]
    rw [h0]; field_simp; ring
  | succ n ih =>
    have hxrec : x (n + 1) = a (n + 1) + (x (n + 2))⁻¹ := hrec (n + 1) (le_refl _)
    have hxn2 : x (n + 2) ≠ 0 := hx (n + 2) (by norm_num)
    have ih' := ih (fun j hj => hrec j (by omega)) (fun j hj => hx j (by omega))
    rw [contDen_succ2, contNum_succ2]
    have key : x (n + 1) * x (n + 2) = a (n + 1) * x (n + 2) + 1 := by
      rw [hxrec]; field_simp
    -- Reduce the goal at depth `n+1` to the induction hypothesis at depth `n`,
    -- using `x (n+1) * x (n+2) = a (n+1) * x (n+2) + 1`.
    have goalEq :
        x 0 * ((a (n + 1) * contDen a (n + 1) + contDen a n) * x (n + 2) + contDen a (n + 1))
          = (a (n + 1) * contNum a (n + 1) + contNum a n) * x (n + 2) + contNum a (n + 1) := by
      have lhs :
          x 0 * ((a (n + 1) * contDen a (n + 1) + contDen a n) * x (n + 2) + contDen a (n + 1))
            = x 0 * (contDen a (n + 1) * (a (n + 1) * x (n + 2) + 1) + contDen a n * x (n + 2)) := by
        ring
      have rhs :
          (a (n + 1) * contNum a (n + 1) + contNum a n) * x (n + 2) + contNum a (n + 1)
            = contNum a (n + 1) * (a (n + 1) * x (n + 2) + 1) + contNum a n * x (n + 2) := by
        ring
      rw [lhs, rhs, ← key]
      -- now both sides are `x (n+2)`-scaled forms of `ih'`
      have := ih'
      -- ih' : x 0 * (contDen a (n+1) * x (n+1) + contDen a n) = contNum a (n+1) * x (n+1) + contNum a n
      calc
        x 0 * (contDen a (n + 1) * (x (n + 1) * x (n + 2)) + contDen a n * x (n + 2))
            = (x 0 * (contDen a (n + 1) * x (n + 1) + contDen a n)) * x (n + 2) := by ring
        _ = (contNum a (n + 1) * x (n + 1) + contNum a n) * x (n + 2) := by rw [ih']
        _ = contNum a (n + 1) * (x (n + 1) * x (n + 2)) + contNum a n * x (n + 2) := by ring
    exact goalEq

end Abstract

section Formal

open scoped LaurentSeries

/-- The step relation for the formal continued fraction: whenever the fractional part of
`G^j f` is nonzero, `G^j f = ⌊G^j f⌋ + (G^{j+1} f)⁻¹`. -/
theorem formal_gaussIter_step (f : ℚ⸨X⸩) (j : ℕ) :
    gaussIter j f
      = formalPartialQuotient j f + (gaussIter (j + 1) f)⁻¹ := by
  have hfract : (fieldLaurentGauss ℚ).fract (gaussIter j f)
      = (gaussIter (j + 1) f)⁻¹ := by
    rw [gaussIter_succ', gauss_eq_inv, inv_inv]
  have hsplit : gaussIter j f
      = (fieldLaurentGauss ℚ).floor (gaussIter j f)
        + (fieldLaurentGauss ℚ).fract (gaussIter j f) := by
    simp [GaussStructure.fract]
  rw [hsplit, hfract]
  rfl

/-- The complete quotient `G^{j+1} f` is nonzero exactly because the fractional part of
`G^j f` is nonzero (`G^{j+1} f = {G^j f}⁻¹`). -/
theorem gaussIter_succ_ne_zero {f : ℚ⸨X⸩} {j : ℕ}
    (h : (fieldLaurentGauss ℚ).fract (gaussIter j f) ≠ 0) :
    gaussIter (j + 1) f ≠ 0 := by
  rw [gaussIter_succ', gauss_eq_inv]
  simpa using h

/-- **Value relation for the formal continued fraction.**  If the formal continued
fraction of `f` has not terminated by depth `k` (i.e. `{G^j f} ≠ 0` for all `j ≤ k`), then
`f` is recovered from the `k`-th convergent continuants and the complete quotient
`G^{k+1} f`:
`f · (Q_k · G^{k+1} f + Q_{k-1}) = P_k · G^{k+1} f + P_{k-1}`,
where `P`, `Q` are the continuants of the formal partial quotients `af_m = ⌊G^m f⌋`. -/
theorem formal_cont_value (f : ℚ⸨X⸩) (k : ℕ)
    (hne : ∀ j ≤ k, (fieldLaurentGauss ℚ).fract (gaussIter j f) ≠ 0) :
    f * (contDen (fun m => formalPartialQuotient m f) (k + 1) * gaussIter (k + 1) f
          + contDen (fun m => formalPartialQuotient m f) k)
      = contNum (fun m => formalPartialQuotient m f) (k + 1) * gaussIter (k + 1) f
          + contNum (fun m => formalPartialQuotient m f) k := by
  have := cont_value (fun m => formalPartialQuotient m f) (fun m => gaussIter m f) k
    (fun j _ => formal_gaussIter_step f j)
    (fun j hj => by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        -- x 0 = f; need f ≠ 0.  If f = 0 then {G⁰ f} = {0} = 0, contradicting hne 0.
        intro hf0
        refine (hne 0 (Nat.zero_le _)) ?_
        rw [show gaussIter 0 f = 0 from hf0]
        simp [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        exact gaussIter_succ_ne_zero (hne i (by omega)))
  simpa using this

end Formal

end QPCF
