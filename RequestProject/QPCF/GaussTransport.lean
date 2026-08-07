import Mathlib
import RequestProject.QPCF.GaussStructure
import RequestProject.QPCF.GaussCategory

/-!
# Transport of Gauss structures across a ring isomorphism

Given a ring isomorphism `e : R ≃+* S` and a Gauss structure `G` on `S`, there is a
canonical Gauss structure `G.transport e` on `R` (integer subring = preimage of `G.O`,
floor = `e⁻¹ ∘ G.floor ∘ e`), and `e` becomes an **isomorphism in the category `Gauss`**
between `G.transport e` and `G` (`GaussIso.ofRingEquiv`).

This is the mechanism used to endow the asymptotic sequence ring `S/∼` with the Gauss
structure of **Example 9.6**: transporting the pointwise Gauss structure of
`C(Ẑ, Q((t)))` (Example 9.5) across the main isomorphism `governingGenIso`.
-/

namespace QPCF

open GaussStructure

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Transport of a Gauss structure across a ring isomorphism.**  If `e : R ≃+* S` and
`G` is a Gauss structure on `S`, the pulled-back structure on `R` has integer subring the
preimage of `G.O` and floor `x ↦ e⁻¹ (⌊e x⌋)`. -/
noncomputable def GaussStructure.transport (G : GaussStructure S) (e : R ≃+* S) :
    GaussStructure R where
  O := G.O.comap e.toRingHom
  floor x := e.symm (G.floor (e x))
  floor_mem := by
    intro x
    simp only [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]
    exact G.floor_mem _
  floor_eq_self := by
    intro x hx
    simp only [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hx
    rw [G.floor_eq_self _ hx, RingEquiv.symm_apply_apply]

@[simp] theorem GaussStructure.transport_floor (G : GaussStructure S) (e : R ≃+* S) (x : R) :
    (G.transport e).floor x = e.symm (G.floor (e x)) := rfl

/-- The forward Gauss morphism `G.transport e → G` given by `e`. -/
noncomputable def GaussHom.ofRingEquiv (G : GaussStructure S) (e : R ≃+* S) :
    GaussHom (G.transport e) G where
  toRingHom := e.toRingHom
  map_O := by
    intro x hx
    simpa only [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hx
  map_floor := by
    intro x
    simp only [GaussStructure.transport_floor, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]

/-- The inverse Gauss morphism `G → G.transport e` given by `e⁻¹`. -/
noncomputable def GaussHom.ofRingEquivSymm (G : GaussStructure S) (e : R ≃+* S) :
    GaussHom G (G.transport e) where
  toRingHom := e.symm.toRingHom
  map_O := by
    intro y hy
    change e.toRingHom (e.symm y) ∈ G.O
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    exact hy
  map_floor := by
    intro y
    simp only [GaussStructure.transport_floor, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]

/-- **`e` is an isomorphism in the category `Gauss`.**  A ring isomorphism `e : R ≃+* S`
lifts to a Gauss isomorphism between the transported structure `G.transport e` on `R` and
`G` on `S`. -/
noncomputable def GaussIso.ofRingEquiv (G : GaussStructure S) (e : R ≃+* S) :
    GaussIso (G.transport e) G where
  hom := GaussHom.ofRingEquiv G e
  inv := GaussHom.ofRingEquivSymm G e
  hom_inv_id := by
    ext x
    simp only [GaussHom.ofRingEquiv, GaussHom.ofRingEquivSymm, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply, RingHom.id_apply]
  inv_hom_id := by
    ext y
    simp only [GaussHom.ofRingEquiv, GaussHom.ofRingEquivSymm, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, RingHom.id_apply]

end QPCF
