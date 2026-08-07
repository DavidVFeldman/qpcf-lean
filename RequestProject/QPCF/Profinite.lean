import Mathlib

/-!
# The profinite completion `Ẑ = lim Z/M!Z` (Section 3.4)

This file builds a concrete model of the profinite completion of `ℤ` used in the paper's
main theorem: the inverse limit
`Ẑ = lim_M Z/M!Z`
of the finite rings `ZMod (M!)` along the reduction maps.  It is realized here as the
subring of compatible systems inside the product `Π M, ZMod (M!)`, and comes with:

* `ZHat` — the compatible-system subring, a compact, totally disconnected, Hausdorff
  topological commutative ring (all instances derived from the product of finite discrete
  rings).
* `ZHat.proj M : ZHat →+* ZMod (M!)` — the (continuous) projection to level `M`.
* `ZHat.ofNat : ℕ → ZHat` — the dense embedding `n ↦ (n mod M!)_M` of the naturals.
* `ZHat.proj_mono` — a higher level determines all lower levels (compatibility).
* `ZHat.exists_proj_subset` — the sets `{y | proj M y = proj M r}` form a neighbourhood
  basis at `r` (the profinite/local-constancy structure).
* `ZHat.frequently_ofNat_proj` — every residue class is hit by arbitrarily large naturals
  (density of `ℕ` in `Ẑ`).
-/

namespace QPCF

open Topology Filter Nat

/-- `(M)!` is never zero, so `ZMod (M!)` is a nonzero finite ring. -/
instance instNeZeroFac (M : ℕ) : NeZero (M !) := ⟨Nat.factorial_ne_zero M⟩

/-- The reduction map `ZMod ((M+1)!) →+* ZMod (M!)`. -/
noncomputable def transZMF (M : ℕ) : ZMod ((M + 1)!) →+* ZMod (M !) :=
  ZMod.castHom (Nat.factorial_dvd_factorial (Nat.le_succ M)) (ZMod (M !))

/-- **The profinite completion `Ẑ`**, as the subring of compatible systems in
`Π M, ZMod (M!)`. -/
def ZHat : Subring (Π M : ℕ, ZMod (M !)) where
  carrier := {x | ∀ M, transZMF M (x (M + 1)) = x M}
  zero_mem' := by intro M; exact map_zero (transZMF M)
  one_mem' := by intro M; exact map_one (transZMF M)
  add_mem' := by
    intro a b ha hb M; simp only [Set.mem_setOf_eq] at *
    rw [Pi.add_apply, Pi.add_apply, map_add, ha, hb]
  mul_mem' := by
    intro a b ha hb M; simp only [Set.mem_setOf_eq] at *
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha, hb]
  neg_mem' := by
    intro a ha M; simp only [Set.mem_setOf_eq] at *
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, ha]

/-- `Ẑ` is closed in the product. -/
theorem ZHat.isClosed : IsClosed (ZHat : Set (Π M : ℕ, ZMod (M !))) := by
  have he : (ZHat : Set (Π M : ℕ, ZMod (M !))) = ⋂ M, {x | transZMF M (x (M + 1)) = x M} := by
    ext x; simp [ZHat]
  rw [he]; apply isClosed_iInter; intro M
  exact isClosed_eq (by fun_prop) (by fun_prop)

instance : CompactSpace ZHat :=
  isCompact_iff_compactSpace.mp ZHat.isClosed.isCompact

example : CommRing ZHat := inferInstance
example : T2Space ZHat := inferInstance
example : TotallyDisconnectedSpace ZHat := inferInstance

/-- The projection `Ẑ →+* ZMod (M!)`. -/
noncomputable def ZHat.proj (M : ℕ) : ZHat →+* ZMod (M !) :=
  (Pi.evalRingHom _ M).comp ZHat.subtype

@[simp] theorem ZHat.proj_apply (M : ℕ) (y : ZHat) :
    ZHat.proj M y = (y : Π M, ZMod (M !)) M := rfl

@[continuity, fun_prop]
theorem ZHat.continuous_proj (M : ℕ) : Continuous (ZHat.proj M) :=
  (continuous_apply M).comp continuous_subtype_val

theorem ZHat.proj_succ (y : ZHat) (M : ℕ) :
    transZMF M (ZHat.proj (M + 1) y) = ZHat.proj M y := y.2 M

/-- **Compatibility: a higher level determines all lower levels.** -/
theorem ZHat.proj_mono (y : ZHat) {M M' : ℕ} (h : M ≤ M') :
    ZMod.castHom (Nat.factorial_dvd_factorial h) (ZMod (M !)) (ZHat.proj M' y) = ZHat.proj M y := by
  induction M', h using Nat.le_induction with
  | base => simp
  | succ M' hMM' ih =>
      rw [← ih, ← ZHat.proj_succ y M', transZMF]
      conv_rhs => rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-- The dense embedding `ℕ → Ẑ`. -/
noncomputable def ZHat.ofNat (n : ℕ) : ZHat :=
  ⟨fun M => (n : ZMod (M !)), by intro M; simp [transZMF]⟩

@[simp] theorem ZHat.proj_ofNat (M n : ℕ) :
    ZHat.proj M (ZHat.ofNat n) = (n : ZMod (M !)) := rfl

/-
**Neighbourhood basis.**  The clopen sets `{y | proj M y = proj M r}` are cofinal in
the neighbourhood filter of `r`; equivalently, they form a neighbourhood basis.
-/
theorem ZHat.exists_proj_subset (r : ZHat) {U : Set ZHat} (hU : U ∈ 𝓝 r) :
    ∃ M : ℕ, {y : ZHat | ZHat.proj M y = ZHat.proj M r} ⊆ U := by
  obtain ⟨V, hV⟩ : ∃ V : Set (Π M : ℕ, ZMod (M !)), V ∈ nhds (r : Π M : ℕ, ZMod (M !)) ∧ (Subtype.val ⁻¹' V) ⊆ U := by
    convert hU using 1;
    rw [ ← Filter.mem_comap, ← nhds_induced ];
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, Set.pi I.toSet (fun M => { (r : Π M : ℕ, ZMod (M !)) M }) ⊆ V := by
    rw [ mem_nhds_iff ] at hV;
    obtain ⟨ t, ht₁, ht₂, ht₃ ⟩ := hV.1;
    rw [ isOpen_pi_iff ] at ht₂;
    grind +qlia;
  refine' ⟨ I.sup id, fun y hy => hV.2 <| hI _ ⟩;
  intro M hM; have := ZHat.proj_mono y ( Finset.le_sup ( f := id ) hM ) ; have := ZHat.proj_mono r ( Finset.le_sup ( f := id ) hM ) ; aesop;

/-- The clopen "cylinder" at level `M` is a neighbourhood of `r`. -/
theorem ZHat.cylinder_mem_nhds (r : ZHat) (M : ℕ) :
    {y : ZHat | ZHat.proj M y = ZHat.proj M r} ∈ 𝓝 r := by
  have hcl : IsOpen {y : ZHat | ZHat.proj M y = ZHat.proj M r} := by
    have : {y : ZHat | ZHat.proj M y = ZHat.proj M r}
        = (ZHat.proj M) ⁻¹' {ZHat.proj M r} := rfl
    rw [this]
    exact (ZHat.continuous_proj M).isOpen_preimage _ (isOpen_discrete _)
  exact hcl.mem_nhds rfl

/-- **Density of `ℕ` in `Ẑ`.**  Every residue class at level `M` is hit by arbitrarily
large naturals. -/
theorem ZHat.frequently_ofNat_proj (r : ZHat) (M : ℕ) :
    ∃ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r := by
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ZMod (M !)) = ZHat.proj M r :=
    ⟨(ZHat.proj M r).val, by simp⟩
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨n0 + (a + 1) * (M !), by nlinarith [Nat.factorial_pos M], ?_⟩
  rw [ZHat.proj_ofNat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hn0]

end QPCF