import Mathlib
import RequestProject.QPCF.GaussStructure

/-!
# Isomorphisms in the category `Gauss` (Sections 9.2, 9.5)

`RequestProject.QPCF.GaussStructure` defines the category `Gauss`: objects are Gauss
structures, morphisms are ring homomorphisms preserving the integer subring and
intertwining the floor (Definition 9.2), with identities `GaussHom.id` and composition
`GaussHom.comp`.

Here we formalize the notion of *isomorphism* in `Gauss` (Section 9.2: "an isomorphism in
`Gauss` is a morphism with a two-sided inverse morphism"), which is the precise shape of
the main theorem's Section-9 reformulation (**Theorem 9.9**: the governing family map is
an isomorphism in `Gauss`).

* `GaussIso G₁ G₂` : a Gauss morphism together with a two-sided inverse Gauss morphism.
* `GaussIso.toRingEquiv` : the underlying ring isomorphism.
* `GaussIso.map_floor`, `GaussIso.map_gauss` : an isomorphism intertwines floors and
  Gauss maps in both directions (Theorem 9.9 for a general Gauss isomorphism).
* `GaussIso.refl`, `GaussIso.symm`, `GaussIso.trans` : the groupoid of isomorphisms.
-/

namespace QPCF

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {G₁ : GaussStructure R} {G₂ : GaussStructure S} {G₃ : GaussStructure T}

/-- **Isomorphism in `Gauss` (Section 9.2).**  A Gauss morphism `hom : G₁ → G₂` together
with a two-sided inverse Gauss morphism `inv : G₂ → G₁`. -/
structure GaussIso (G₁ : GaussStructure R) (G₂ : GaussStructure S) where
  /-- the forward Gauss morphism -/
  hom : GaussHom G₁ G₂
  /-- the inverse Gauss morphism -/
  inv : GaussHom G₂ G₁
  /-- left inverse -/
  hom_inv_id : inv.toRingHom.comp hom.toRingHom = RingHom.id R
  /-- right inverse -/
  inv_hom_id : hom.toRingHom.comp inv.toRingHom = RingHom.id S

namespace GaussIso

/-- The underlying ring isomorphism of a Gauss isomorphism. -/
def toRingEquiv (e : GaussIso G₁ G₂) : R ≃+* S where
  toFun := e.hom.toRingHom
  invFun := e.inv.toRingHom
  left_inv x := by
    have := congrArg (fun φ => φ x) e.hom_inv_id
    simpa using this
  right_inv x := by
    have := congrArg (fun φ => φ x) e.inv_hom_id
    simpa using this
  map_mul' := by simp
  map_add' := by simp

@[simp] theorem toRingEquiv_apply (e : GaussIso G₁ G₂) (x : R) :
    e.toRingEquiv x = e.hom.toRingHom x := rfl

/-- A Gauss isomorphism intertwines the floors: `φ ⌊x⌋ = ⌊φ x⌋`. -/
theorem map_floor (e : GaussIso G₁ G₂) (x : R) :
    e.hom.toRingHom (G₁.floor x) = G₂.floor (e.hom.toRingHom x) :=
  e.hom.map_floor x

/-- A Gauss isomorphism intertwines the Gauss maps wherever `{x}` is a unit
(**Theorem 9.9** for a general Gauss isomorphism). -/
theorem map_gauss (e : GaussIso G₁ G₂) (x : R) (hx : IsUnit (G₁.fract x)) :
    e.hom.toRingHom (G₁.gauss x) = G₂.gauss (e.hom.toRingHom x) :=
  e.hom.map_gauss x hx

/-- The identity Gauss isomorphism. -/
def refl (G : GaussStructure R) : GaussIso G G where
  hom := GaussHom.id G
  inv := GaussHom.id G
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The inverse of a Gauss isomorphism. -/
def symm (e : GaussIso G₁ G₂) : GaussIso G₂ G₁ where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Composition of Gauss isomorphisms. -/
def trans (e : GaussIso G₁ G₂) (f : GaussIso G₂ G₃) : GaussIso G₁ G₃ where
  hom := f.hom.comp e.hom
  inv := e.inv.comp f.inv
  hom_inv_id := by
    show (e.inv.toRingHom.comp f.inv.toRingHom).comp (f.hom.toRingHom.comp e.hom.toRingHom)
        = RingHom.id R
    have h1 := e.hom_inv_id
    have h2 := f.hom_inv_id
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    have : f.inv.toRingHom (f.hom.toRingHom (e.hom.toRingHom x)) = e.hom.toRingHom x := by
      have := congrArg (fun φ => φ (e.hom.toRingHom x)) h2
      simpa using this
    rw [this]
    have := congrArg (fun φ => φ x) h1
    simpa using this
  inv_hom_id := by
    show (f.hom.toRingHom.comp e.hom.toRingHom).comp (e.inv.toRingHom.comp f.inv.toRingHom)
        = RingHom.id T
    have h1 := e.inv_hom_id
    have h2 := f.inv_hom_id
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    have : e.hom.toRingHom (e.inv.toRingHom (f.inv.toRingHom x)) = f.inv.toRingHom x := by
      have := congrArg (fun φ => φ (f.inv.toRingHom x)) h1
      simpa using this
    rw [this]
    have := congrArg (fun φ => φ x) h2
    simpa using this

end GaussIso

end QPCF
