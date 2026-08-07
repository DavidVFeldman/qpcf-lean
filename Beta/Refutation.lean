import Beta.Base

/-!
# Consequences of the order-direction defect

These statements record why the requested β1 slice cannot faithfully be built on the
literal base from the design document.  Since that base is empty, every universal
"resolved at every remainder point" condition is vacuous.  In particular the requested
`√2 ∉ Sβ` regression cannot hold, independently of the details of the resolution arms.
-/

namespace QPCF.Beta

set_option autoImplicit false

/-- Every pointwise resolution predicate holds for every sequence on the literally
specified (empty) remainder. -/
theorem documented_resolution_vacuous
    (Resolved : (ℕ → ℝ) → DocumentedRemainder → Prop) (a : ℕ → ℝ) :
    ∀ U : DocumentedRemainder, Resolved a U := by
  intro U
  exact False.elim (documentedFree_empty U.1 U.2)

/-- Abstract form of the obstruction to R2: a space defined by resolution at every
point of the literally specified remainder contains the constant `√2` sequence. -/
theorem documented_sqrtTwo_mem_every_resolution_space
    (Resolved : (ℕ → ℝ) → DocumentedRemainder → Prop) :
    (fun _ : ℕ => Real.sqrt 2) ∈ {a : ℕ → ℝ | ∀ U, Resolved a U} := by
  exact documented_resolution_vacuous Resolved _

/-- Likewise, the pointwise irrational forward claim over the literal remainder is
vacuous, so it cannot certify any nontrivial on-set tracking statement. -/
theorem documented_forward_vacuous
    (P : DocumentedRemainder → Prop) : ∀ U : DocumentedRemainder, P U := by
  intro U
  exact False.elim (documentedFree_empty U.1 U.2)

end QPCF.Beta
