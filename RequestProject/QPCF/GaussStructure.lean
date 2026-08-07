import Mathlib

/-!
# Gauss structures and functoriality (Section 9)

This file formalizes the abstract framework of Section 9:

* `GaussStructure R` (Definition 9.1): a commutative ring `R` together with an integer
  subring `O` and a floor map `R → R` landing in `O` and fixing `O`.  The fractional
  part `fract x = x - ⌊x⌋` and the (partially defined) Gauss map `G x = (fract x)⁻¹`
  are derived.
* `GaussHom` (Definition 9.2): a ring homomorphism preserving `O` and the floor.  We
  prove (`GaussHom.map_gauss`) that such a morphism automatically *intertwines the
  Gauss maps*: `φ (G x) = G (φ x)` whenever `fract x` is a unit — this is the abstract
  content of Theorem 9.9.
* `GaussHom.id` and `GaussHom.comp`: the category `Gauss`.
* `realGauss` (Example 9.3): the classical Gauss structure `(ℝ, ℤ, ⌊·⌋, 1/{·})`.
-/

namespace QPCF

variable {R S T : Type*}

/-- **Definition 9.1 (Gauss structure).**  A Gauss structure on a commutative ring `R`
is an integer subring `O` together with a floor map `R → R` taking values in `O` and
restricting to the identity on `O`. -/
structure GaussStructure (R : Type*) [CommRing R] where
  /-- the integer subring -/
  O : Subring R
  /-- the floor map -/
  floor : R → R
  /-- the floor lands in the integer subring -/
  floor_mem : ∀ x, floor x ∈ O
  /-- the floor fixes the integer subring -/
  floor_eq_self : ∀ x ∈ O, floor x = x

namespace GaussStructure

variable [CommRing R] [CommRing S] [CommRing T]

/-- The fractional part `{x} = x - ⌊x⌋`. -/
def fract (G : GaussStructure R) (x : R) : R := x - G.floor x

/-- The Gauss map `G(x) = {x}⁻¹`, defined via `Ring.inverse` (a genuine inverse exactly
when `{x}` is a unit). -/
noncomputable def gauss (G : GaussStructure R) (x : R) : R := Ring.inverse (G.fract x)

end GaussStructure

/-- **Definition 9.2 (morphism of Gauss structures).**  A ring homomorphism preserving
the integer subring and commuting with the floor. -/
structure GaussHom [CommRing R] [CommRing S]
    (G₁ : GaussStructure R) (G₂ : GaussStructure S) where
  /-- the underlying ring homomorphism -/
  toRingHom : R →+* S
  /-- the integer subring is preserved -/
  map_O : ∀ x ∈ G₁.O, toRingHom x ∈ G₂.O
  /-- the floor is intertwined -/
  map_floor : ∀ x, toRingHom (G₁.floor x) = G₂.floor (toRingHom x)

namespace GaussHom

variable [CommRing R] [CommRing S] [CommRing T]
variable {G₁ : GaussStructure R} {G₂ : GaussStructure S} {G₃ : GaussStructure T}

/-
A Gauss morphism intertwines the fractional part.
-/
theorem map_fract (φ : GaussHom G₁ G₂) (x : R) :
    φ.toRingHom (G₁.fract x) = G₂.fract (φ.toRingHom x) := by
  simp +decide [ GaussStructure.fract, φ.map_floor ]

/-
**Intertwining of the Gauss maps (abstract Theorem 9.9).**  A Gauss morphism `φ`
commutes with the Gauss map at every point `x` where `{x}` is a unit:
`φ (G x) = G (φ x)`.
-/
theorem map_gauss (φ : GaussHom G₁ G₂) (x : R) (hx : IsUnit (G₁.fract x)) :
    φ.toRingHom (G₁.gauss x) = G₂.gauss (φ.toRingHom x) := by
  obtain ⟨ u, hu ⟩ := hx.exists_left_inv;
  have := congr_arg φ.toRingHom hu; norm_num [ GaussStructure.gauss, GaussStructure.fract ] at this ⊢;
  rw [ show φ.toRingHom ( Ring.inverse ( x - G₁.floor x ) ) = φ.toRingHom u from ?_ ];
  · grind +suggestions;
  · rw [ Ring.inverse ];
    split_ifs with h;
    · exact congr_arg _ ( by rw [ show h.unit⁻¹ = u from by exact Units.inv_eq_of_mul_eq_one_left hu ] );
    · exact False.elim ( h ( by simpa [ GaussStructure.fract ] using hx ) )

/-- The identity Gauss morphism. -/
def id (G : GaussStructure R) : GaussHom G G where
  toRingHom := RingHom.id R
  map_O := by intro x hx; simpa using hx
  map_floor := by intro x; simp

/-- Composition of Gauss morphisms. -/
def comp (ψ : GaussHom G₂ G₃) (φ : GaussHom G₁ G₂) : GaussHom G₁ G₃ where
  toRingHom := ψ.toRingHom.comp φ.toRingHom
  map_O := by
    intro x hx
    simpa using ψ.map_O _ (φ.map_O x hx)
  map_floor := by
    intro x
    simp only [RingHom.comp_apply]
    rw [φ.map_floor, ψ.map_floor]

end GaussHom

/-- **Example 9.3 (Real continued fractions).**  The classical Gauss structure
`(ℝ, ℤ, ⌊·⌋, x ↦ 1/{x})`. -/
noncomputable def realGauss : GaussStructure ℝ where
  O := (Int.castRingHom ℝ).range
  floor x := ((⌊x⌋ : ℤ) : ℝ)
  floor_mem := by
    intro x
    exact ⟨⌊x⌋, rfl⟩
  floor_eq_self := by
    intro x hx
    obtain ⟨m, rfl⟩ := hx
    simp

end QPCF