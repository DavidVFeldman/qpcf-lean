import Gamma.Dictionary

/-! # `B / Fin` and the space of regimes

A *finite-difference homomorphism* `B → B'` (`FinHom`) is a map on members that
respects equality up to finite sets and preserves intersections, complements and the
empty set up to finite sets: exactly a homomorphism of Boolean algebras
`B / Fin → B' / Fin`, expressed on representatives.  A `FinIso` is a pair of such
maps, inverse to each other up to finite sets: an isomorphism
`B / Fin ≅ B' / Fin`.

* A `FinHom B B'` pulls regimes of `B'` back to regimes of `B`, continuously
  (`FinHom.pullback`).
* A continuous map `X_B' → X_B` pushes members of `B` forward to members of `B'`
  modulo finite sets (`FinHom.ofContinuous`).
* Hence `B / Fin ≅ B' / Fin` iff `X_B ≃ₜ X_B'` (`nonempty_finIso_iff`), and, with
  `nonempty_quotientRingEquiv_iff`, iff `A_B ≅ A_B'` (`classification`).
-/

namespace QPCF.Gamma

open Topology
open Classical

set_option autoImplicit false

/-- Equality up to a finite set. -/
def FinEq {B : GoverningStructure} (S T : BSet B) : Prop := (symmDiff S.1 T.1).Finite

theorem FinEq.symm {B : GoverningStructure} {S T : BSet B} (h : FinEq S T) : FinEq T S := by
  unfold FinEq at *
  rw [symmDiff_comm]
  exact h

/-- A homomorphism `B / Fin → B' / Fin`, given on representatives. -/
structure FinHom (B B' : GoverningStructure) where
  toFun : BSet B → BSet B'
  map_finEq : ∀ S T : BSet B, FinEq S T → FinEq (toFun S) (toFun T)
  map_inter : ∀ S T : BSet B,
    FinEq (toFun ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩)
      ⟨(toFun S).1 ∩ (toFun T).1, B'.inter_mem (toFun S).2 (toFun T).2⟩
  map_compl : ∀ S : BSet B,
    FinEq (toFun ⟨S.1ᶜ, B.compl_mem S.2⟩) ⟨(toFun S).1ᶜ, B'.compl_mem (toFun S).2⟩
  map_empty : FinEq (toFun ⟨∅, empty_mem B⟩) ⟨∅, empty_mem B'⟩

/-- An isomorphism `B / Fin ≅ B' / Fin`, given on representatives. -/
structure FinIso (B B' : GoverningStructure) where
  toHom : FinHom B B'
  invHom : FinHom B' B
  left_inv : ∀ S : BSet B, FinEq (invHom.toFun (toHom.toFun S)) S
  right_inv : ∀ T : BSet B', FinEq (toHom.toFun (invHom.toFun T)) T

variable (B B' : GoverningStructure)

/-- Regimes do not distinguish members that differ by a finite set. -/
theorem mem_of_finEq (U : gammaRemainder B) {S T : BSet B} (h : FinEq S T)
    (hS : U.1.Mem S) : U.1.Mem T := by
  have hU : U ∈ basicClopen B S := hS
  rw [(basicClopen_eq_iff B S T).mpr h] at hU
  exact hU

/-! ## Pulling regimes back along a finite-difference homomorphism -/

/-- The regime of `B` obtained from a regime of `B'` through `f : B / Fin → B' / Fin`. -/
noncomputable def FinHom.pullback (f : FinHom B B') (V : gammaRemainder B') :
    gammaRemainder B :=
  ⟨{ Mem := fun S => V.1.Mem (f.toFun S)
     empty_not_mem := by
       intro h
       exact V.1.empty_not_mem (mem_of_finEq B' V f.map_empty h)
     inter_mem := by
       intro S T hS hT
       exact mem_of_finEq B' V (f.map_inter S T).symm (V.1.inter_mem hS hT)
     superset_mem := by
       intro S T hST hS
       have hEq : S = ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ :=
         Subtype.ext (Set.inter_eq_left.mpr hST).symm
       have h1 : V.1.Mem (f.toFun ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩) := by
         rw [← hEq]; exact hS
       have h2 := mem_of_finEq B' V (f.map_inter S T) h1
       exact V.1.superset_mem
         (S := ⟨(f.toFun S).1 ∩ (f.toFun T).1, B'.inter_mem (f.toFun S).2 (f.toFun T).2⟩)
         Set.inter_subset_right h2
     decisive := by
       intro S
       rcases V.1.decisive (f.toFun S) with h | h
       · exact Or.inl h
       · exact Or.inr (mem_of_finEq B' V (f.map_compl S).symm h) }, by
    intro S hS
    let E : BSet B := ⟨∅, empty_mem B⟩
    let Uv : BSet B := ⟨(∅ : Set ℕ)ᶜ, B.compl_mem (empty_mem B)⟩
    have hSU : FinEq S Uv := by
      unfold FinEq
      refine hS.subset ?_
      intro n hn
      rcases Set.mem_symmDiff.mp hn with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (h2 (fun hn' => hn')).elim
      · exact h2
    have h1 : FinEq (f.toFun S) (f.toFun Uv) := f.map_finEq _ _ hSU
    have h2 : FinEq (f.toFun Uv) ⟨(f.toFun E).1ᶜ, B'.compl_mem (f.toFun E).2⟩ := f.map_compl E
    have hEfin : (f.toFun E).1.Finite := by
      refine f.map_empty.subset ?_
      intro n hn
      exact Set.mem_symmDiff.mpr (Or.inl ⟨hn, fun hn' => hn'⟩)
    have h3 : V.1.Mem ⟨(f.toFun E).1ᶜ, B'.compl_mem (f.toFun E).2⟩ :=
      V.2 _ (by rw [compl_compl]; exact hEfin)
    exact mem_of_finEq B' V h1.symm (mem_of_finEq B' V h2.symm h3)⟩

theorem continuous_pullback (f : FinHom B B') : Continuous (f.pullback B B') := by
  rw [(basicClopen_basis B).continuous_iff]
  rintro s ⟨S, rfl⟩
  exact (basicClopen_isClopen B' (f.toFun S)).isOpen

theorem pullback_pullback (g : FinHom B' B) (f : FinHom B B')
    (h : ∀ S : BSet B, FinEq (g.toFun (f.toFun S)) S) (U : gammaRemainder B) :
    f.pullback B B' (g.pullback B' B U) = U := by
  apply Subtype.ext
  apply GammaUltrafilter.ext
  intro S
  show U.1.Mem (g.toFun (f.toFun S)) ↔ U.1.Mem S
  exact ⟨mem_of_finEq B U (h S), mem_of_finEq B U (h S).symm⟩

/-! ## Pushing members forward along a continuous map of regimes -/

/-- The member of `B'` whose basic clopen is the preimage of `Ŝ`. -/
noncomputable def preBSet (k : gammaRemainder B' → gammaRemainder B) (hk : Continuous k)
    (S : BSet B) : BSet B' :=
  Classical.choose (isClopen_eq_basicClopen B' ((basicClopen_isClopen B S).preimage hk))

theorem preBSet_spec (k : gammaRemainder B' → gammaRemainder B) (hk : Continuous k)
    (S : BSet B) : k ⁻¹' basicClopen B S = basicClopen B' (preBSet B B' k hk S) :=
  Classical.choose_spec (isClopen_eq_basicClopen B' ((basicClopen_isClopen B S).preimage hk))

/-- A continuous map `X_B' → X_B` induces a homomorphism `B / Fin → B' / Fin`. -/
noncomputable def FinHom.ofContinuous (k : gammaRemainder B' → gammaRemainder B)
    (hk : Continuous k) : FinHom B B' where
  toFun := preBSet B B' k hk
  map_finEq S T h := (basicClopen_eq_iff B' _ _).mp (by
    rw [← preBSet_spec, ← preBSet_spec, (basicClopen_eq_iff B S T).mpr h])
  map_inter S T := (basicClopen_eq_iff B' _ _).mp (by
    simp only [basicClopen_inter, ← preBSet_spec, Set.preimage_inter])
  map_compl S := (basicClopen_eq_iff B' _ _).mp (by
    simp only [basicClopen_compl, ← preBSet_spec, Set.preimage_compl])
  map_empty := (basicClopen_eq_iff B' _ _).mp (by
    simp only [basicClopen_empty, ← preBSet_spec, Set.preimage_empty])

/-! ## The equivalence -/

/-- **`B / Fin ≅ B' / Fin` iff `X_B ≃ₜ X_B'`.** -/
theorem nonempty_finIso_iff :
    Nonempty (FinIso B B') ↔ Nonempty (gammaRemainder B ≃ₜ gammaRemainder B') := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨⟨⟨φ.invHom.pullback B' B, φ.toHom.pullback B B',
      pullback_pullback B B' φ.invHom φ.toHom φ.left_inv,
      pullback_pullback B' B φ.toHom φ.invHom φ.right_inv⟩,
      continuous_pullback B' B φ.invHom, continuous_pullback B B' φ.toHom⟩⟩
  · rintro ⟨h⟩
    refine ⟨⟨FinHom.ofContinuous B B' h.symm h.symm.continuous,
      FinHom.ofContinuous B' B h h.continuous, ?_, ?_⟩⟩
    · intro S
      apply (basicClopen_eq_iff B _ _).mp
      show basicClopen B (preBSet B' B h h.continuous
        (preBSet B B' h.symm h.symm.continuous S)) = basicClopen B S
      rw [← preBSet_spec, ← preBSet_spec]
      ext U
      simp
    · intro T
      apply (basicClopen_eq_iff B' _ _).mp
      show basicClopen B' (preBSet B B' h.symm h.symm.continuous
        (preBSet B' B h h.continuous T)) = basicClopen B' T
      rw [← preBSet_spec, ← preBSet_spec]
      ext V
      simp

/-- **Classification.**  For governing structures `B` and `B'` the following are
equivalent: `A_B ≅ A_B'` as rings; `B / Fin ≅ B' / Fin`; `X_B ≃ₜ X_B'`. -/
theorem classification :
    (Nonempty ((SGammaSubring B ⧸ RingHom.ker (SGammaPhi B)) ≃+*
      (SGammaSubring B' ⧸ RingHom.ker (SGammaPhi B'))) ↔ Nonempty (FinIso B B')) ∧
    (Nonempty (FinIso B B') ↔ Nonempty (gammaRemainder B ≃ₜ gammaRemainder B')) :=
  ⟨(nonempty_quotientRingEquiv_iff B B').trans (nonempty_finIso_iff B B').symm,
    nonempty_finIso_iff B B'⟩

end QPCF.Gamma
