import Mathlib
import RequestProject.QPCF.GaussStructure

/-!
# Pointwise Gauss structures on continuous functions (Example 9.5, generic form)

Example 9.5 of the paper builds the Gauss structure on `C(Ẑ, Q((t)))` — continuous
functions from the profinite completion `Ẑ` to `Q((t))` — with integer subring
`C(Ẑ, Q[t⁻¹])`, and floor and Gauss map defined *pointwise*.  The paper observes that
these pointwise operations preserve continuity.

This file records the *generic mechanism*: given any topological space `X` and any Gauss
structure `G` on a topological commutative ring `R` **whose floor is continuous**, the
pointwise floor endows `C(X, R)` with a Gauss structure `continuousMapGauss`.  The
integer subring is the continuous functions valued in `G.O`, and the floor is
post-composition with `G.floor`.

The concrete instance `C(Ẑ, Q((t)))` is obtained by taking `R = Q((t))` (whose floor is
continuous, see `RequestProject.QPCF.LaurentFloorContinuous`) and `X = Ẑ`.
-/

namespace QPCF

open GaussStructure

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {X : Type*} [TopologicalSpace X]
variable (G : GaussStructure R)

/-- The subring of `C(X, R)` consisting of the continuous functions valued in the integer
subring `G.O`.  This is the "pointwise integer subring" `C(X, O)`. -/
def continuousMapIntSubring : Subring C(X, R) where
  carrier := {f | ∀ x, f x ∈ G.O}
  zero_mem' := by intro x; simp
  one_mem' := by intro x; simp
  add_mem' := by
    intro f g hf hg x; simpa using G.O.add_mem (hf x) (hg x)
  neg_mem' := by
    intro f hf x; simpa using G.O.neg_mem (hf x)
  mul_mem' := by
    intro f g hf hg x; simpa using G.O.mul_mem (hf x) (hg x)

/-- The pointwise floor on `C(X, R)`: post-composition with the (continuous) floor of
`G`. -/
noncomputable def continuousMapFloor (hfloor : Continuous G.floor) (f : C(X, R)) : C(X, R) :=
  ⟨G.floor ∘ f, hfloor.comp f.continuous⟩

omit [IsTopologicalRing R] in
@[simp] theorem continuousMapFloor_apply (hfloor : Continuous G.floor) (f : C(X, R)) (x : X) :
    continuousMapFloor G hfloor f x = G.floor (f x) := rfl

/-- **Example 9.5 (generic).**  The pointwise Gauss structure on `C(X, R)` induced by a
Gauss structure `G` on `R` with continuous floor.  The integer subring is `C(X, G.O)`
and the floor is applied pointwise. -/
noncomputable def continuousMapGauss (hfloor : Continuous G.floor) :
    GaussStructure C(X, R) where
  O := continuousMapIntSubring G
  floor := continuousMapFloor G hfloor
  floor_mem := by
    intro f x; simpa [continuousMapFloor] using G.floor_mem (f x)
  floor_eq_self := by
    intro f hf
    ext x
    simpa [continuousMapFloor] using G.floor_eq_self (f x) (hf x)

end QPCF
