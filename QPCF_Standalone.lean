import Mathlib

/-
# `QPCF_Standalone.lean` — the entire formalization in a single self-contained file

This file is a machine-generated consolidation of the modular development under
`RequestProject/QPCF/` (imported via `RequestProject/Main.lean`) together with the
paper cross-reference capstone `RequestProject/QPCF_All.lean`.  It depends only on
`Mathlib`; every other module has been inlined, in dependency order, each inside its
own `section ... end` so that per-file `open`/`set_option` scoping is preserved.

Reading it top to bottom reproduces the whole formalization of

  *On some rings of continued fractions with asymptotically polynomial
   partial quotients*  (`qpcf_final.tex`; original `qpcf_article-6.pdf`).

The paper cross-reference (the `QPCF.Paper.paper_*` names) and the `#print axioms`
audit of the headline results appear in the final section.  All results depend only
on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000
set_option grind.warning false



/- ######################################################################
   ##  RequestProject.QPCF.Profinite
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.GaussStructure
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.FieldLaurentGauss
   ###################################################################### -/
section
/-!
# The formal Laurent-series Gauss structure over an arbitrary field (Examples 9.4, 9.7)

`RequestProject.QPCF.GaussExamples` builds the Gauss structure on `Q((t))` concretely.
Here we record the *same* construction over an arbitrary field `K`, which the paper uses
in two of its examples:

* **Example 9.4 (Formal Laurent series).**  `K = ℚ` gives the formal Gauss map of
  Section 2 on `Q((t))`.
* **Example 9.7 (p-adic Laurent series).**  `K = ℚ_[p]` gives the non-Archimedean Gauss
  structure on `Q_p((t))`, showing the framework is not restricted to the rational
  setting.

The integer subring is `K[t⁻¹]` (Laurent series supported on nonpositive exponents) and
the floor is the *polynomial part* — the truncation keeping the coefficients of
exponent `≤ 0`.
-/

namespace QPCF

open HahnSeries

variable (K : Type*) [Field K]

/-- A Laurent series over `K` is a *polynomial in `t⁻¹`* exactly when all its
coefficients at positive exponents vanish. -/
def IsPolyPartField (f : LaurentSeries K) : Prop := ∀ i : ℤ, 0 < i → f.coeff i = 0

variable {K}

theorem isPolyPartField_zero : IsPolyPartField K (0 : LaurentSeries K) := by
  intro i _; simp

theorem isPolyPartField_one : IsPolyPartField K (1 : LaurentSeries K) := by
  intro i hi; by_cases hi' : i = 0 <;> simp_all

theorem isPolyPartField_add {f g : LaurentSeries K}
    (hf : IsPolyPartField K f) (hg : IsPolyPartField K g) : IsPolyPartField K (f + g) := by
  intro i hi; simp [hf i hi, hg i hi]

theorem isPolyPartField_neg {f : LaurentSeries K} (hf : IsPolyPartField K f) :
    IsPolyPartField K (-f) := by
  intro i hi; simp [hf i hi]

theorem isPolyPartField_mul {f g : LaurentSeries K}
    (hf : IsPolyPartField K f) (hg : IsPolyPartField K g) : IsPolyPartField K (f * g) := by
  intro i hi
  rw [HahnSeries.coeff_mul, Finset.sum_eq_zero]
  simp_all [Finset.mem_addAntidiagonal]
  intro a b ha hb hab; have := hf a; have := hg b; simp_all [IsPolyPartField]
  grind

variable (K) in
/-- The integer subring `K[t⁻¹]` of `K((t))`. -/
def fieldLaurentIntSubring : Subring (LaurentSeries K) where
  carrier := {f | IsPolyPartField K f}
  zero_mem' := isPolyPartField_zero
  one_mem' := isPolyPartField_one
  add_mem' := isPolyPartField_add
  neg_mem' := isPolyPartField_neg
  mul_mem' := isPolyPartField_mul

/-- The formal floor on `K((t))`: the polynomial part, i.e. the truncation keeping the
coefficients of nonpositive exponent. -/
noncomputable def fieldLaurentFloor (f : LaurentSeries K) : LaurentSeries K :=
  HahnSeries.truncLT (1 : ℤ) f

theorem fieldLaurentFloor_mem (f : LaurentSeries K) :
    IsPolyPartField K (fieldLaurentFloor f) := by
  intro i hi
  simp [fieldLaurentFloor, HahnSeries.coeff_truncLT]
  grind

theorem fieldLaurentFloor_eq_self (f : LaurentSeries K) (hf : IsPolyPartField K f) :
    fieldLaurentFloor f = f := by
  ext i; simp [fieldLaurentFloor]; exact fun hi => (hf i (by linarith)).symm

variable (K) in
/-- **Examples 9.4 / 9.7.**  The formal Laurent-series Gauss structure over any field `K`:
`(K((t)), K[t⁻¹], polynomial part, G)`. -/
noncomputable def fieldLaurentGauss : GaussStructure (LaurentSeries K) where
  O := fieldLaurentIntSubring K
  floor := fieldLaurentFloor
  floor_mem := fieldLaurentFloor_mem
  floor_eq_self := fieldLaurentFloor_eq_self

/-- **Example 9.7 (p-adic Laurent series).**  The non-Archimedean Gauss structure on
`Q_p((t))`. -/
noncomputable def padicLaurentGauss (p : ℕ) [Fact p.Prime] :
    GaussStructure (LaurentSeries ℚ_[p]) :=
  fieldLaurentGauss ℚ_[p]

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.FormalGaussMap
   ###################################################################### -/
section
/-!
# Valuation behaviour of the formal Gauss map (Section 2.2, Construction 2.5)

This file records the basic `t`-adic valuation ("order") behaviour of the formal Gauss
map `G` on `K((t))` from `RequestProject.QPCF.FieldLaurentGauss`, which underlies
Construction 2.5 (the formal continued fraction) and Lemma 5.1.

For `f ∈ K((t))`:

* `fract_coeff` : the formal fractional part `{f} = f - ⌊f⌋` keeps exactly the coefficients
  of *positive* exponent (it is the "small" part).
* `order_fract_ge_one` : hence, when nonzero, `{f}` has `t`-adic order `≥ 1` (it is `O(t)`).
* `gauss_eq_inv` : the Gauss map is genuine inversion of the fractional part,
  `G(f) = {f}⁻¹`, when `{f} ≠ 0`.
* `order_gauss_le_neg_one` / `order_gauss_eq` : therefore `G(f)` has order
  `= -order({f}) ≤ -1`; its formal floor is a *nonconstant* polynomial in `t⁻¹`, i.e. the
  next formal partial quotient has **positive degree** `= order({f})`.  This is the
  positivity claim of Construction 2.5 (formal partial quotients at depth `≥ 1` take
  positive-degree/positive-integer values).
-/

namespace QPCF

open HahnSeries GaussStructure

variable {K : Type*} [Field K]

/-- The `t`-adic order of an inverse is the negative of the order (in the field
`K((t))`). -/
theorem order_inv_eq {g : LaurentSeries K} (hg : g ≠ 0) : g⁻¹.order = -g.order := by
  have h1 : (g * g⁻¹).order = g.order + g⁻¹.order := order_mul hg (by simpa using hg)
  rw [mul_inv_cancel₀ hg, HahnSeries.order_one] at h1
  omega

/-- The formal fractional part `{f}` keeps exactly the positive-exponent coefficients of
`f`: `{f}.coeff i = 0` for `i ≤ 0` and `= f.coeff i` for `i ≥ 1`. -/
theorem fract_coeff (f : LaurentSeries K) :
    ((fieldLaurentGauss K).fract f).coeff = fun i => if i < 1 then 0 else f.coeff i := by
  funext i
  simp only [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_sub,
    HahnSeries.coeff_truncLT]
  split_ifs <;> ring

/-- **Construction 2.5 (smallness of the fractional part).**  When nonzero, the formal
fractional part `{f}` has `t`-adic order `≥ 1`, i.e. `{f} = O(t)`. -/
theorem order_fract_ge_one {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    1 ≤ ((fieldLaurentGauss K).fract f).order := by
  rw [HahnSeries.le_order_iff_forall h]
  intro j hj
  simp only [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_sub,
    HahnSeries.coeff_truncLT]
  rw [if_pos hj]; ring

/-- The Gauss map is genuine inversion of the fractional part. -/
theorem gauss_eq_inv (f : LaurentSeries K) :
    (fieldLaurentGauss K).gauss f = ((fieldLaurentGauss K).fract f)⁻¹ := by
  rw [GaussStructure.gauss, Ring.inverse_eq_inv']

/-- **Construction 2.5 (positive degree at depth ≥ 1).**  When `{f} ≠ 0`, the Gauss image
`G(f) = {f}⁻¹` has `t`-adic order `= -order({f})`. -/
theorem order_gauss_eq {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    ((fieldLaurentGauss K).gauss f).order = -((fieldLaurentGauss K).fract f).order := by
  rw [gauss_eq_inv, order_inv_eq h]

/-- **Construction 2.5.**  When `{f} ≠ 0`, the Gauss image `G(f)` has order `≤ -1`: its
polynomial part (the next formal partial quotient) is a nonconstant polynomial in `t⁻¹`,
i.e. it has positive degree. -/
theorem order_gauss_le_neg_one {f : LaurentSeries K} (h : (fieldLaurentGauss K).fract f ≠ 0) :
    ((fieldLaurentGauss K).gauss f).order ≤ -1 := by
  rw [order_gauss_eq h]
  have := order_fract_ge_one h
  omega

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.LaurentRational
   ###################################################################### -/
section
/-!
# Rationality and valuation of formal Laurent series (Lemma 6.2)

This file records the algebraic facts about the field of formal Laurent series `Q((t))`
underlying **Lemma 6.2** of Section 6.2.

* `IsRat f` : `f ∈ Q((t))` is a *rational function of `t`*, i.e. lies in the image of the
  field `Q(t) = RatFunc ℚ` under the canonical embedding `Q(t) ↪ Q((t))`.
* `ratLaurentSubring` : the rational functions form a subfield/subring of `Q((t))`
  (closed under `+`, `*`, `neg`, and containing the constants).
* `IsRat.inv` : the inverse of a rational Laurent series is rational (`Q(t)` is a field).
* **Lemma 6.2 (corrected characterization).** `mul_isRat_iff`: for `f ≠ 0`, the product
  `f * g` is rational *iff* `g = r * f⁻¹` for some `r : RatFunc ℚ` — the precise true form
  of the paper's false biconditional "a product is rational iff both factors are rational".
* **Lemma 6.2 (one-sided cancellation).** `isRat_of_mul_left` / `isRat_of_mul_right`:
  if `f * g` is rational and `g` (resp. `f`) is a *nonzero* rational, then `f` (resp. `g`)
  is rational.  These are the special cases of `mul_isRat_iff` with a rational cofactor.
* `order_mul_eq` : the `t`-adic valuation is additive on nonzero elements
  (`v(f·g) = v(f)+v(g)`), the valuation content of Lemma 6.2(i).

## A correction to the paper

The final sentence of Lemma 6.2 asserts that *"a product of formal Laurent series is
rational iff both factors are rational"*, hence that the product of two irrationals is
irrational.  This is **false**: if `f` is irrational then so is `f⁻¹` (a field is closed
under inverses), yet their product `f · f⁻¹ = 1` is rational.  The precise **true** form of
the intended biconditional is `mul_isRat_iff`: for `f ≠ 0`, the product `f * g` is rational
iff `g` is a rational-function multiple of `f⁻¹`.  From it both the one-sided cancellation
(`isRat_of_mul_left` / `isRat_of_mul_right` — the only form Section 6 actually uses) and the
counterexample follow as special cases.
-/

namespace QPCF

open LaurentSeries HahnSeries

/-- `f ∈ Q((t))` is a *rational function of `t`* when it lies in the image of the
canonical field embedding `Q(t) = RatFunc ℚ ↪ Q((t))`. -/
def IsRat (f : ℚ⸨X⸩) : Prop := ∃ r : RatFunc ℚ, (r : ℚ⸨X⸩) = f

theorem isRat_zero : IsRat 0 := ⟨0, by simp⟩

theorem isRat_one : IsRat 1 := ⟨1, by simp⟩

theorem IsRat.add {f g : ℚ⸨X⸩} (hf : IsRat f) (hg : IsRat g) : IsRat (f + g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by rw [← ha, ← hb]; push_cast; ring⟩

theorem IsRat.mul {f g : ℚ⸨X⸩} (hf : IsRat f) (hg : IsRat g) : IsRat (f * g) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a * b, by rw [← ha, ← hb]; push_cast; ring⟩

theorem IsRat.neg {f : ℚ⸨X⸩} (hf : IsRat f) : IsRat (-f) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨-a, by rw [← ha]; push_cast; ring⟩

theorem IsRat.inv {f : ℚ⸨X⸩} (hf : IsRat f) : IsRat f⁻¹ := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a⁻¹, by rw [← ha]; exact map_inv₀ _ a⟩

/-- The rational functions form a subring of `Q((t))`. -/
def ratLaurentSubring : Subring (ℚ⸨X⸩) where
  carrier := {f | IsRat f}
  zero_mem' := isRat_zero
  one_mem' := isRat_one
  add_mem' := IsRat.add
  neg_mem' := IsRat.neg
  mul_mem' := IsRat.mul

/-- **Lemma 6.2 (corrected).**  If `f * g` is rational and `g` is a nonzero rational,
then `f` is rational.  (Contrast the paper's incorrect claim that a product of two
irrationals is always irrational.) -/
theorem isRat_of_mul_right {f g : ℚ⸨X⸩} (hfg : IsRat (f * g)) (hg : IsRat g) (hg0 : g ≠ 0) :
    IsRat f := by
  have : f = (f * g) * g⁻¹ := by field_simp
  rw [this]; exact hfg.mul hg.inv

/-- **Lemma 6.2 (corrected).**  If `f * g` is rational and `f` is a nonzero rational,
then `g` is rational. -/
theorem isRat_of_mul_left {f g : ℚ⸨X⸩} (hfg : IsRat (f * g)) (hf : IsRat f) (hf0 : f ≠ 0) :
    IsRat g := by
  have : g = (f * g) * f⁻¹ := by
    rw [mul_comm f g, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
  rw [this]; exact hfg.mul hf.inv

/-- **Lemma 6.2 (corrected characterization).**  For a *nonzero* Laurent series `f`, the
product `f * g` is rational **iff** the cofactor `g` is a rational-function multiple of
`f⁻¹`.  This is the precise, *true* form of the paper's (false) biconditional "a product
of formal Laurent series is rational iff both factors are rational": the product of two
nonzero series `f, g` is rational exactly when `g ∈ Q(t)·f⁻¹`, the special case `g = f⁻¹`
(`r = 1`) recovering the counterexample `f·f⁻¹ = 1`.  Both one-sided cancellations
(`isRat_of_mul_left`/`_right`) and the closure of `Q(t)` under products are immediate
consequences. -/
theorem mul_isRat_iff {f g : ℚ⸨X⸩} (hf0 : f ≠ 0) :
    IsRat (f * g) ↔ ∃ r : RatFunc ℚ, g = (r : ℚ⸨X⸩) * f⁻¹ := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr]
    rw [mul_comm f g, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [← mul_assoc, mul_comm f (r : ℚ⸨X⸩), mul_assoc, mul_inv_cancel₀ hf0, mul_one]

/-- The precise correction of the paper's sentence "a product of two irrationals is
irrational": for nonzero `f`, the product `f * g` is *irrational* unless `g` is a
rational-function multiple of `f⁻¹`.  In particular a product of two irrationals fails to
be irrational exactly in the reciprocal case, which is why the paper's blanket claim is
false. -/
theorem not_isRat_mul_of_not_reciprocal {f g : ℚ⸨X⸩} (hf0 : f ≠ 0)
    (h : ∀ r : RatFunc ℚ, g ≠ (r : ℚ⸨X⸩) * f⁻¹) : ¬ IsRat (f * g) := by
  rw [mul_isRat_iff hf0]
  rintro ⟨r, hr⟩
  exact h r hr

/-- The paper's claim "the product of two irrationals is irrational" is **false**:
`f` and `f⁻¹` are both irrational whenever `f` is, yet their product is `1`, which is
rational.  This lemma exhibits the counterexample for any irrational `f`. -/
theorem not_irrational_product_irrational {f : ℚ⸨X⸩} (hf0 : f ≠ 0) (hf : ¬ IsRat f) :
    ¬ IsRat f ∧ ¬ IsRat f⁻¹ ∧ IsRat (f * f⁻¹) := by
  refine ⟨hf, ?_, ?_⟩
  · intro h; exact hf (by simpa [inv_inv] using h.inv)
  · rw [mul_inv_cancel₀ hf0]; exact isRat_one

/-- **Lemma 6.2(i) (valuation additivity).**  The `t`-adic valuation `v = order` is
additive on nonzero Laurent series. -/
theorem order_mul_eq {f g : ℚ⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order :=
  HahnSeries.order_mul hf hg

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.FormalContinuedFraction
   ###################################################################### -/
section
/-!
# The formal continued fraction (Construction 2.5) and termination ⇒ rationality

This file builds the **iterated** formal Gauss map on `Q((t)) = LaurentSeries ℚ`,
turning the single-step results of `RequestProject.QPCF.FormalGaussMap` into the formal
continued fraction of **Construction 2.5**, and proves one direction of the
characterization of termination:

* `gaussIter m f = G^m f` — the iterated formal Gauss map.
* `formalPartialQuotient m f = ⌊G^m f⌋` — the `m`-th formal partial quotient `af_m`.
* `Terminates f` — the formal continued fraction *terminates* when some iterate has
  vanishing fractional part (`{G^m f} = 0`), i.e. `G^m f` is already a polynomial in
  `t⁻¹`.  This is exactly the terminating condition of Construction 2.5.
* **`terminates_isRat`** — *if the formal continued fraction terminates then `f` is a
  rational function* (`f ∈ Q(t)`, in the sense of `QPCF.IsRat`).  This is the "easy"
  direction of Construction 2.5's statement that *"the formal continued fraction
  terminates iff `F ∈ Q(t)`"*.  (The converse — Proposition 3.5 — rests on the
  degree-growth Lemma 5.2 and is not formalized here.)

The proof of `terminates_isRat` is a clean induction using two facts that are of
independent interest:

* `isRat_floor` : the formal floor `⌊g⌋` of any Laurent series is a rational function
  (it is a Laurent *polynomial*: `⌊g⌋ = truncLT 1 g` has finite support, being bounded
  above by `0` and below by the `t`-adic order of `g`); and
* `isRat_of_isRat_gauss` : if `G(g)` is rational then so is `g` (since
  `g = ⌊g⌋ + {g}` and `{g} = G(g)⁻¹`).
-/

namespace QPCF

open HahnSeries GaussStructure LaurentSeries
open scoped RatFunc

/-- The iterated formal Gauss map `G^m` on `Q((t))` (Construction 2.5). -/
noncomputable def gaussIter (m : ℕ) (f : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).gauss^[m] f

@[simp] theorem gaussIter_zero (f : ℚ⸨X⸩) : gaussIter 0 f = f := rfl

theorem gaussIter_succ (m : ℕ) (f : ℚ⸨X⸩) :
    gaussIter (m + 1) f = gaussIter m ((fieldLaurentGauss ℚ).gauss f) := by
  simp only [gaussIter, Function.iterate_succ, Function.comp_apply]

theorem gaussIter_succ' (m : ℕ) (f : ℚ⸨X⸩) :
    gaussIter (m + 1) f = (fieldLaurentGauss ℚ).gauss (gaussIter m f) := by
  simp only [gaussIter, Function.iterate_succ', Function.comp_apply]

/-- The `m`-th formal partial quotient `af_m(n) = ⌊G^m F⌋` (Construction 2.5). -/
noncomputable def formalPartialQuotient (m : ℕ) (f : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).floor (gaussIter m f)

/-- The formal continued fraction of `f` **terminates** if some iterate has vanishing
fractional part (equivalently `G^m f` is already a polynomial in `t⁻¹`).  This is the
terminating condition of Construction 2.5. -/
def Terminates (f : ℚ⸨X⸩) : Prop :=
  ∃ m, (fieldLaurentGauss ℚ).fract (gaussIter m f) = 0

/-- Every monomial `c · t^k` is a rational function. -/
theorem isRat_single (k : ℤ) (c : ℚ) : IsRat (single k c) := by
  refine ⟨RatFunc.X ^ k * (Polynomial.C c : RatFunc ℚ), ?_⟩
  have hcoe : ∀ r : RatFunc ℚ, (r : ℚ⸨X⸩) = algebraMap (RatFunc ℚ) ℚ⸨X⸩ r := fun _ => rfl
  rw [hcoe, map_mul, map_zpow₀]
  rw [show algebraMap (RatFunc ℚ) ℚ⸨X⸩ RatFunc.X = single 1 1 from RatFunc.coe_X]
  rw [show algebraMap (RatFunc ℚ) ℚ⸨X⸩ (Polynomial.C c : RatFunc ℚ) = single 0 c from by
        rw [← hcoe, ← RatFunc.coe_coe, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply]]
  rw [← RatFunc.single_zpow, single_mul_single]; simp

/-- A Laurent series whose support is contained in a finite set of exponents is a
finite `ℚ`-linear combination of monomials, hence a rational function. -/
theorem isRat_of_support_subset (s : Finset ℤ) :
    ∀ x : ℚ⸨X⸩, x.support ⊆ ↑s → IsRat x := by
  induction s using Finset.induction with
  | empty =>
    intro x hx
    simp only [Finset.coe_empty, Set.subset_empty_iff] at hx
    have hx0 : x = 0 := by
      ext i
      have : i ∉ x.support := by rw [hx]; exact Set.notMem_empty i
      simpa [HahnSeries.mem_support] using this
    rw [hx0]; exact isRat_zero
  | insert a s _ ih =>
    intro x hx
    set x' := x - single a (x.coeff a) with hx'
    have hsub : x'.support ⊆ ↑s := by
      intro y hy
      rw [HahnSeries.mem_support] at hy
      by_cases hya : y = a
      · exfalso; apply hy; simp [hx', hya]
      · have hyx : y ∈ x.support := by
          rw [HahnSeries.mem_support]
          simp only [hx', HahnSeries.coeff_sub, HahnSeries.coeff_single] at hy
          simpa [hya] using hy
        have hmem := hx hyx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
        rcases hmem with h | h
        · exact absurd h hya
        · exact h
    have hxeq : x = x' + single a (x.coeff a) := by rw [hx']; ring
    rw [hxeq]
    exact (ih x' hsub).add (isRat_single a (x.coeff a))

/-- Any Laurent series with finite support is a rational function. -/
theorem isRat_of_support_finite {x : ℚ⸨X⸩} (h : x.support.Finite) : IsRat x := by
  apply isRat_of_support_subset h.toFinset
  intro y hy; simp only [Set.Finite.coe_toFinset]; exact hy

/-- The formal floor `⌊g⌋ = truncLT 1 g` has finite support: it is contained in the
integer interval `[order g, 0]`. -/
theorem support_floor_finite (g : ℚ⸨X⸩) :
    ((fieldLaurentGauss ℚ).floor g).support.Finite := by
  show (HahnSeries.truncLT (1 : ℤ) g).support.Finite
  rw [HahnSeries.support_truncLT]
  have hbb : BddBelow g.support := ⟨g.order, fun y hy => order_le_of_coeff_ne_zero hy⟩
  obtain ⟨L, hL⟩ := hbb
  apply Set.Finite.subset (Set.finite_Icc L 0)
  intro y hy
  simp only [Set.mem_setOf_eq] at hy
  simp only [Set.mem_Icc]
  exact ⟨hL hy.1, by omega⟩

/-- **The formal floor is a rational function.**  `⌊g⌋` is a Laurent polynomial, hence
lies in `Q(t)`. -/
theorem isRat_floor (g : ℚ⸨X⸩) : IsRat ((fieldLaurentGauss ℚ).floor g) :=
  isRat_of_support_finite (support_floor_finite g)

/-- **If `G(g)` is rational, so is `g`.**  Indeed `g = ⌊g⌋ + {g}` and `{g} = G(g)⁻¹`. -/
theorem isRat_of_isRat_gauss {g : ℚ⸨X⸩}
    (h : IsRat ((fieldLaurentGauss ℚ).gauss g)) : IsRat g := by
  have hsplit : g = (fieldLaurentGauss ℚ).floor g + (fieldLaurentGauss ℚ).fract g := by
    simp [GaussStructure.fract]
  have hfr : (fieldLaurentGauss ℚ).fract g = ((fieldLaurentGauss ℚ).gauss g)⁻¹ := by
    rw [gauss_eq_inv, inv_inv]
  rw [hsplit, hfr]
  exact (isRat_floor g).add h.inv

/-- Auxiliary induction: if the `m`-th iterate of the formal Gauss map has vanishing
fractional part, then `f` is rational. -/
theorem fract_gaussIter_zero_isRat :
    ∀ (m : ℕ) (f : ℚ⸨X⸩), (fieldLaurentGauss ℚ).fract (gaussIter m f) = 0 → IsRat f := by
  intro m
  induction m with
  | zero =>
    intro f hm
    rw [gaussIter_zero] at hm
    have hf : f = (fieldLaurentGauss ℚ).floor f := by
      rw [GaussStructure.fract, sub_eq_zero] at hm; exact hm
    rw [hf]; exact isRat_floor f
  | succ n ih =>
    intro f hm
    rw [gaussIter_succ] at hm
    exact isRat_of_isRat_gauss (ih _ hm)

/-- **Construction 2.5 (termination ⇒ rationality).**  If the formal continued fraction
of `f ∈ Q((t))` terminates, then `f` is a rational function `f ∈ Q(t)`. -/
theorem terminates_isRat {f : ℚ⸨X⸩} (h : Terminates f) : IsRat f := by
  obtain ⟨m, hm⟩ := h
  exact fract_gaussIter_zero_isRat m f hm

/-- When `g` has nonpositive `t`-adic order, its formal floor has *exactly* the same
order (the leading, most-negative-exponent, term is kept by the polynomial-part
truncation). -/
theorem order_floor_eq_of_order_nonpos {g : ℚ⸨X⸩} (hg : g ≠ 0) (h : g.order ≤ 0) :
    ((fieldLaurentGauss ℚ).floor g).order = g.order := by
  have hcoeff_order : ((fieldLaurentGauss ℚ).floor g).coeff g.order = g.coeff g.order := by
    simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT]
    rw [if_pos (by omega)]
  have hne : g.coeff g.order ≠ 0 := fun hz => hg (coeff_order_eq_zero.mp hz)
  have hfloor_ne : (fieldLaurentGauss ℚ).floor g ≠ 0 := by
    intro hzero; rw [hzero] at hcoeff_order; simp at hcoeff_order; exact hne hcoeff_order.symm
  apply le_antisymm
  · exact order_le_of_coeff_ne_zero (hcoeff_order ▸ hne)
  · rw [HahnSeries.le_order_iff_forall hfloor_ne]
    intro j hj
    simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT]
    have hzero : g.coeff j = 0 := coeff_eq_zero_of_lt_order (by omega)
    split_ifs <;> simp [hzero]

/-- **Construction 2.5 (positive degree at depth ≥ 1).**  Whenever the fractional part of
`G^m f` is nonzero (so the continued fraction does not terminate at depth `m`), the next
formal partial quotient `af_{m+1} = ⌊G^{m+1} f⌋` has `t`-adic order `≤ -1`: it is a
nonconstant polynomial in `t⁻¹`, i.e. it has **positive degree** (as a polynomial in `n`,
for the associated sequence). -/
theorem formalPartialQuotient_order_le_neg_one {f : ℚ⸨X⸩} {m : ℕ}
    (h : (fieldLaurentGauss ℚ).fract (gaussIter m f) ≠ 0) :
    (formalPartialQuotient (m + 1) f).order ≤ -1 := by
  have hord : (gaussIter (m + 1) f).order ≤ -1 := by
    rw [gaussIter_succ']; exact order_gauss_le_neg_one h
  have hne : gaussIter (m + 1) f ≠ 0 := by
    intro hz; rw [hz, HahnSeries.order_zero] at hord; omega
  unfold formalPartialQuotient
  rw [order_floor_eq_of_order_nonpos hne (by omega)]
  exact hord

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Lemma51
   ###################################################################### -/
section
/-!
# Lemma 5.1 (Rational constant exhaustion)

This file formalizes **Lemma 5.1** of Section 5.1:

> Let `f ∈ Q((t))` be irrational, and suppose `Gᵐ(f) = c + g` where `c ∈ Q>0` and
> `0 ≠ g ∈ tQ[[t]]`.  Then after at most `ℓ(c)` further applications of `G` (where `ℓ(c)`
> is the continued-fraction length of `c ∈ Q`), the formal Gauss map produces a formal
> partial quotient of positive degree.

## The arithmetic formal Gauss map

The paper's formal Gauss map (Section 2.2) is the **arithmetic** one: the formal floor
`⌊F⌋` is the *quasi-polynomial* `n ↦ ⌊F(1/n)⌋` of Corollary 2.3 (it rounds the rational
constant term to an integer), and `G(F)(n) = 1/{F}(n)`.  This differs from the purely
*algebraic* Gauss map of `RequestProject.QPCF.FormalContinuedFraction` (which uses the
Laurent polynomial part `truncLT 1`), precisely in its treatment of the rational constant
term — and that difference is exactly what Lemma 5.1 is about.

We model the arithmetic Gauss map on `Q((t)) = LaurentSeries ℚ` in the regime where a
series `F` has nonnegative `t`-adic order (`F = c + O(t)`, i.e. it is in the "rational
constant" phase `c + g`):

* `afract F = F - C ⌊F.coeff 0⌋` — the arithmetic fractional part (subtract the integer
  part of the constant term `c = F.coeff 0`).  Its constant term is `Int.fract c`.
* `agauss F = (afract F)⁻¹` — the arithmetic Gauss map.

The **key observation** is that the constant terms of the iterates follow the ordinary
`ℚ`-Gauss map `ratGauss c = 1/⌊c⌋`-remainder `= (Int.fract c)⁻¹`, whose iteration is the
ordinary continued-fraction algorithm on the rational `c`.  This terminates
(`ratGauss_exhausts`), after which the fractional part is the pure tail `g`, whose inverse
has negative order — a **positive-degree** partial quotient.

## Main results

* `ratGauss_exhausts` — the crux (finiteness of the continued fraction of a rational):
  iterating `x ↦ (Int.fract x)⁻¹` from any `c ∈ ℚ` reaches an integer (`Int.fract = 0`).
* `lemma_5_1` — the arithmetic Gauss map, started from a rational-constant phase `c + g`
  with `c > 0` and nonzero tail `g`, produces a negative-order iterate after finitely many
  steps.
* `lemma_5_1_positive_degree` — restated: that iterate's formal floor has positive degree
  (`order ≤ -1`).
-/

namespace QPCF

open HahnSeries LaurentSeries GaussStructure
open scoped Classical

/-! ## The rational Gauss map and its termination -/

/-- The ordinary (real/rational) Gauss map `x ↦ 1/{x}`, i.e. inversion of the fractional
part.  On a rational `c` its iteration is the continued-fraction algorithm on `c`. -/
def ratGauss (x : ℚ) : ℚ := (Int.fract x)⁻¹

/-
**Denominator descent.**  If the fractional part of a rational `x` is nonzero, then
one step of the rational Gauss map strictly decreases the denominator.
-/
theorem ratGauss_den_lt {x : ℚ} (hx : Int.fract x ≠ 0) : (ratGauss x).den < x.den := by
  unfold ratGauss;
  rw [ Rat.inv_def ];
  rw [ Rat.divInt_eq_div, div_eq_mul_inv ];
  erw [ Rat.mul_den ] ; norm_num;
  split_ifs ; simp_all +decide;
  refine' lt_of_le_of_lt ( Nat.div_le_self _ _ ) _;
  rw [ ← Int.ofNat_lt, Int.natAbs_of_nonneg ( Rat.num_nonneg.mpr ( Int.fract_nonneg x ) ) ] ; simpa [ Rat.lt_iff ] using Int.fract_lt_one x

/-
**The crux of Lemma 5.1 (rational-constant exhaustion).**  Iterating the rational
Gauss map `x ↦ (Int.fract x)⁻¹` from any rational `c` reaches an integer (i.e. a point
with vanishing fractional part) after finitely many steps.  This is the finiteness of the
continued fraction of a rational number.
-/
theorem ratGauss_exhausts (c : ℚ) : ∃ L : ℕ, Int.fract (ratGauss^[L] c) = 0 := by
  by_contra! h_contra;
  -- By definition of `ratGauss`, the sequence of denominators is strictly decreasing.
  have h_denom_decreasing : StrictAnti (fun L => (ratGauss^[L] c).den) := by
    refine' strictAnti_nat_of_succ_lt _;
    intro n; rw [ Function.iterate_succ_apply' ] ; exact ratGauss_den_lt ( h_contra n ) ;
  exact absurd ( Set.infinite_range_of_injective h_denom_decreasing.injective ) ( Set.not_infinite.mpr <| Set.finite_iff_bddAbove.mpr ⟨ _, Set.forall_mem_range.mpr fun L => h_denom_decreasing.antitone L.zero_le ⟩ )

/-! ## The arithmetic formal Gauss map on `Q((t))` -/

/-- The **arithmetic** fractional part on `Q((t))`: subtract the integer part
`⌊F.coeff 0⌋` of the constant term.  (In the rational-constant phase `F = c + g`, this is
`{c} + g`, matching the paper's `{F}(n) = F(n) − ⌊F(n)⌋` for large `n`.) -/
noncomputable def afract (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - HahnSeries.C (⌊F.coeff 0⌋ : ℚ)

/-- The **arithmetic** formal Gauss map on `Q((t))`, `G(F) = 1/{F}`. -/
noncomputable def agauss (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (afract F)⁻¹

@[simp] theorem afract_coeff_zero (F : ℚ⸨X⸩) : (afract F).coeff 0 = Int.fract (F.coeff 0) := by
  unfold afract
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, Int.fract]

theorem afract_coeff_ne (F : ℚ⸨X⸩) {i : ℤ} (hi : i ≠ 0) : (afract F).coeff i = F.coeff i := by
  unfold afract
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi, sub_zero]

/-
The tail `F - C(F.coeff 0)` of `afract F` equals that of `F`.
-/
theorem afract_sub_const (F : ℚ⸨X⸩) :
    afract F - HahnSeries.C ((afract F).coeff 0) = F - HahnSeries.C (F.coeff 0) := by
  rw [afract_coeff_zero, afract, sub_sub, ← map_add]
  congr 2
  rw [Int.floor_add_fract]

/-! ## Order/leading-coefficient facts about inversion -/

/-
Inversion of an order-`0` (nonzero-constant-term) Laurent series: the inverse again
has order `0`, and its constant term is the inverse of the original constant term.
-/
theorem inv_order_zero {h : ℚ⸨X⸩} (h0 : h.order = 0) (hne : h ≠ 0) :
    (h⁻¹).order = 0 ∧ (h⁻¹).coeff 0 = (h.coeff 0)⁻¹ := by
  have h_inv_order : order h⁻¹ = 0 := by
    grind +suggestions;
  have h_inv_coeff : (h * h⁻¹).coeff 0 = h.coeff 0 * (h⁻¹).coeff 0 := by
    convert HahnSeries.coeff_mul_order_add_order h h⁻¹ using 1;
    · rw [ h0, h_inv_order, add_zero ];
    · rw [ HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h0, h_inv_order ];
  rw [ mul_inv_cancel₀ hne ] at h_inv_coeff;
  exact ⟨ h_inv_order, eq_inv_of_mul_eq_one_right <| h_inv_coeff.symm.trans <| by erw [ HahnSeries.coeff_one ] ; aesop ⟩

/-
Inversion of a nonzero series of order `≥ 1` yields a series of negative order.
-/
theorem inv_order_neg {h : ℚ⸨X⸩} (h1 : 1 ≤ h.order) (hne : h ≠ 0) : (h⁻¹).order < 0 := by
  rw [ QPCF.order_inv_eq hne ];
  cases h1 : order h <;> aesop

/-
If the inverse of a nonzero series is a constant, the series itself is a constant.
-/
theorem inv_const_of_const {h : ℚ⸨X⸩} (_hne : h ≠ 0)
    (hc : h⁻¹ - HahnSeries.C ((h⁻¹).coeff 0) = 0) : h - HahnSeries.C (h.coeff 0) = 0 := by
  -- From `hc`, `h⁻¹ = HahnSeries.C ((h⁻¹).coeff 0)` (rearrange `h⁻¹ - C a = 0`).
  have h_inv_const : h⁻¹ = C ((h⁻¹).coeff 0) := by
    exact eq_of_sub_eq_zero hc;
  rw [ eq_comm ] at h_inv_const;
  replace h_inv_const := congr_arg ( fun x => x⁻¹ ) h_inv_const ; simp_all +decide [ inv_inv ] ;
  rw [ ← h_inv_const, sub_eq_zero ];
  erw [ HahnSeries.inv_single ] ; aesop

/-! ## One step and one terminal step of the arithmetic Gauss map -/

/-
**One rational-phase step.**  If `F` is in the rational-constant phase (`order ≥ 0`)
with nonzero tail and *non-integer* constant term `c = F.coeff 0`, then `agauss F` is again
in the rational-constant phase with nonzero tail, and its constant term is `ratGauss c`.
-/
theorem agauss_step {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) (hnint : Int.fract (F.coeff 0) ≠ 0) :
    0 ≤ (agauss F).order ∧ agauss F - HahnSeries.C ((agauss F).coeff 0) ≠ 0 ∧
      (agauss F).coeff 0 = ratGauss (F.coeff 0) := by
  refine' ⟨ _, _, _ ⟩;
  · -- Since `afract F` is nonzero, we can apply `inv_order_zero` to get `(agauss F).order = 0`.
    have h_order_zero : (agauss F).order = 0 := by
      apply (inv_order_zero _ _).left;
      · refine' le_antisymm _ _;
        · refine' HahnSeries.order_le_of_coeff_ne_zero _;
          aesop;
        · -- Since $F$ has order at least $0$, and the floor of $F$ is a constant polynomial, the order of $F - \text{floor}(F)$ is at least $0$.
          have h_order_afract : ∀ i : ℤ, i < 0 → (afract F).coeff i = 0 := by
            intro i hi
            rw [afract_coeff_ne F (ne_of_lt hi)]
            exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
          grind +suggestions;
      · exact fun h => hnint <| by simpa [ afract_coeff_zero ] using congr_arg ( fun f => f.coeff 0 ) h;
    linarith;
  · intro h;
    convert inv_const_of_const ( show afract F ≠ 0 from ?_ ) h using 1;
    · grind +suggestions;
    · exact ne_of_apply_ne ( fun f => f.coeff 0 ) ( by simpa [ afract_coeff_zero ] using hnint );
  · rw [ show agauss F = ( afract F ) ⁻¹ from rfl ];
    rw [ inv_order_zero _ _ |>.2 ];
    · rw [ afract_coeff_zero, ratGauss ];
    · refine' le_antisymm _ _;
      · refine' HahnSeries.order_le_of_coeff_ne_zero _;
        aesop;
      · -- Since $F$ has order at least $0$, and the floor of $F$ is a constant polynomial, the order of $F - \text{floor}(F)$ is at least $0$.
        have h_order_afract : ∀ i : ℤ, i < 0 → (afract F).coeff i = 0 := by
          intro i hi
          rw [afract_coeff_ne F (ne_of_lt hi)]
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
        grind +suggestions;
    · exact fun h => hnint <| by simpa [ afract_coeff_zero ] using congr_arg ( fun f => f.coeff 0 ) h;

/-
**The terminal step.**  When the constant term of `F` is an integer (`Int.fract = 0`),
the arithmetic fractional part is the pure tail `g`; since `g ≠ 0` has order `≥ 1`, the
Gauss image `agauss F` has negative order — a partial quotient of positive degree.
-/
theorem agauss_terminal {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) (hint : Int.fract (F.coeff 0) = 0) :
    (agauss F).order < 0 := by
  -- By `fract_coeff_ne` (with `i ≠ 0`) and `HahnSeries.coeff_eq_zero_of_lt_order` (with `i < 0 ≤ F.order`), we get `(afract F).coeff i = F.coeff i = 0` for `i < 0`.
  have h_afract_lt_zero : ∀ i < 0, (afract F).coeff i = 0 := by
    intro i hi
    rw [afract_coeff_ne F (ne_of_lt hi)]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hord)
  have h_afract_ge_one : 1 ≤ (afract F).order := by
    refine' le_of_not_gt fun h => _;
    have h_afract_zero : (afract F).coeff ((afract F).order) = 0 := by
      cases lt_or_eq_of_le ( show order ( afract F ) ≤ 0 from Int.le_of_lt_add_one h ) <;> aesop;
    have hne : afract F ≠ 0 := by
      rw [afract]
      have hc : (⌊F.coeff 0⌋ : ℚ) = F.coeff 0 := by
        have h0 := hint; rw [Int.fract] at h0; linarith
      rw [hc]; exact htail
    exact HahnSeries.coeff_order_ne_zero hne h_afract_zero
  apply inv_order_neg h_afract_ge_one
  intro h
  rw [h, HahnSeries.order_zero] at h_afract_ge_one
  exact absurd h_afract_ge_one (by norm_num)

/-
**Invariant along the run.**  As long as the rational Gauss iterates
`ratGauss^[j] c` have not reached an integer for `j < L`, the arithmetic Gauss iterates
`agauss^[L] F` stay in the rational-constant phase, keep a nonzero tail, and track the
rational Gauss iterates on the constant term.
-/
theorem agauss_iterate_invariant {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∀ L : ℕ, (∀ j < L, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) →
      0 ≤ (agauss^[L] F).order ∧
      agauss^[L] F - HahnSeries.C ((agauss^[L] F).coeff 0) ≠ 0 ∧
      (agauss^[L] F).coeff 0 = ratGauss^[L] (F.coeff 0) := by
  intro L hL;
  induction' L with L ih;
  · aesop;
  · rw [ Function.iterate_succ_apply' ];
    convert agauss_step _ _ _ using 1;
    · simp +decide [ Function.iterate_succ_apply', ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) ];
    · exact ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.1;
    · exact ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.2.1;
    · rw [ ih ( fun j hj => hL j ( Nat.lt_succ_of_lt hj ) ) |>.2.2 ] ; exact hL L ( Nat.lt_succ_self L )

/-! ## Lemma 5.1 -/

/-
**Lemma 5.1 (Rational constant exhaustion).**  Suppose `F ∈ Q((t))` is in the
rational-constant phase `F = c + g`: it has nonnegative `t`-adic order, positive rational
constant term `c = F.coeff 0 > 0`, and a nonzero tail `g = F − C c ≠ 0` (so
`0 ≠ g ∈ tQ[[t]]`).  Then after finitely many applications of the arithmetic Gauss map the
iterate has negative order — i.e. the formal Gauss map produces a formal partial quotient
of positive degree.

(The hypothesis `c > 0` is the paper's `c ∈ Q>0`; the number of steps is at most
`ℓ(c) + 1`, `ℓ(c)` being the continued-fraction length of `c`.)
-/
theorem lemma_5_1 {F : ℚ⸨X⸩} (hord : 0 ≤ F.order) (_hpos : 0 < F.coeff 0)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, (agauss^[L] F).order < 0 := by
  have := @agauss_iterate_invariant;
  -- Apply `ratGauss_exhausts` to `F.coeff 0`.
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, Int.fract (ratGauss^[L₀] (F.coeff 0)) = 0 :=
    ratGauss_exhausts (F.coeff 0)
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, (∀ j < L₁, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) ∧ Int.fract (ratGauss^[L₁] (F.coeff 0)) = 0 := by
    exact ⟨ Nat.find ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ), fun j hj => Nat.find_min ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ) hj, Nat.find_spec ( ⟨ L₀, hL₀ ⟩ : ∃ L₀, Int.fract ( ratGauss^[L₀] ( F.coeff 0 ) ) = 0 ) ⟩;
  specialize this hord htail L₁ hL₁.1;
  exact ⟨ L₁ + 1, by simpa only [ Function.iterate_succ_apply' ] using agauss_terminal ( by aesop ) ( by aesop ) ( by aesop ) ⟩

/-
**Lemma 5.1, positive-degree form.**  The negative-order iterate of `lemma_5_1` has a
formal floor (polynomial part) of positive degree: its `t`-adic order is `≤ -1`, so it is a
nonconstant polynomial in `t⁻¹`.
-/
theorem lemma_5_1_positive_degree {F : ℚ⸨X⸩} (hord : 0 ≤ F.order) (hpos : 0 < F.coeff 0)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, ((fieldLaurentGauss ℚ).floor (agauss^[L] F)).order ≤ -1 := by
  obtain ⟨ L, hL ⟩ := lemma_5_1 hord hpos htail;
  use L;
  rw [ order_floor_eq_of_order_nonpos ];
  · exact Int.le_of_lt_add_one hL;
  · aesop;
  · exact le_of_lt hL

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Compactness
   ###################################################################### -/
section
open Filter Topology

/-!
# Degree growth and compactness (Section 5)

This file formalizes the *abstract topological content* of the uniformity argument of
Section 5 — the step where a **pointwise** divergence statement is upgraded to a
**uniform** one using compactness of the parameter space `Ẑ`.

In the paper, `X = Ẑ` is the profinite completion of `ℤ`, and `s K r = ∑_{j ≤ K} e_j(r)`
is the total degree of the first `K` formal partial quotients of the governing Laurent
series `L(r)`.  Each `s K` is locally constant (hence continuous), the partial sums are
monotone in `K`, and Lemma 5.2 gives pointwise divergence.  The genuinely topological
core of Lemma 5.3 is then:

* `uniform_of_pointwise` — on a compact space, a monotone family whose super-level sets
  are open and which diverges pointwise, diverges *uniformly*.
* `uniform_of_pointwise₂` (**Corollary 5.4**) — the same for the minimum of two such
  families.

We also record the elementary number-theoretic input feeding the pointwise hypothesis:

* `partialSum_tendsto_of_infinitely_pos` — if `e : ℕ → ℕ` has infinitely many positive
  terms, its partial sums exceed every bound (the abstract content of **Lemma 5.2**).
-/

namespace QPCF

/-
**Abstract content of Lemma 5.2.**  If `e : ℕ → ℕ` has infinitely many positive
terms, then its partial sums `∑_{j < K} e j` exceed every bound for large `K`.
-/
theorem partialSum_tendsto_of_infinitely_pos (e : ℕ → ℕ)
    (h : ∀ N : ℕ, ∃ j, N ≤ j ∧ 0 < e j) :
    ∀ M : ℕ, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, e j := by
  -- Let's choose any $M$.
  intro M
  induction' M with M ih;
  · exact Exists.elim ( h 0 ) fun N hN => ⟨ N + 1, by rw [ Finset.sum_range_succ ] ; aesop ⟩;
  · obtain ⟨ K, hK ⟩ := ih;
    obtain ⟨ j, hj₁, hj₂ ⟩ := h K; use j + 1; rw [ Finset.sum_range_succ ] ; linarith [ show ∑ j ∈ Finset.range j, e j ≥ ∑ j ∈ Finset.range K, e j from Finset.sum_le_sum_of_subset ( Finset.range_mono hj₁ ) ] ;

/-
**Abstract content of Lemma 5.3 (Uniform degree growth).**  Let `X` be a compact
space and `s : ℕ → X → ℕ` a family that is monotone in `K` at each point, whose
super-level sets `{x | M < s K x}` are open, and which diverges pointwise.  Then it
diverges uniformly: for every `M` there is a single `K` with `M < s K x` for all `x`.
-/
theorem uniform_of_pointwise {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ → X → ℕ)
    (hmono : ∀ x : X, Monotone fun K => s K x)
    (hopen : ∀ (K M : ℕ), IsOpen {x : X | M < s K x})
    (hpt : ∀ (x : X) (M : ℕ), ∃ K, M < s K x) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < s K x := by
  intro M;
  -- By compactness, there exists a finite subcover of {x | M < s K x}.
  have h_finite_subcover : ∃ Ks : Finset ℕ, ⋃ K ∈ Ks, {x : X | M < s K x} = Set.univ := by
    have h_compact : IsCompact (Set.univ : Set X) := by
      exact isCompact_univ;
    have := h_compact.elim_finite_subcover ( fun K => { x | M < s K x } ) ( fun K => hopen K M ) ( by aesop ) ; aesop;
  obtain ⟨ Ks, hKs ⟩ := h_finite_subcover;
  exact ⟨ Finset.sup Ks id, fun x => by rcases Set.mem_iUnion₂.1 ( hKs.symm ▸ Set.mem_univ x ) with ⟨ K, hK, hx ⟩ ; exact lt_of_lt_of_le hx ( hmono x ( Finset.le_sup ( f := id ) hK ) ) ⟩

/-
**Corollary 5.4.**  Uniform simultaneous degree growth for two families.
-/
theorem uniform_of_pointwise₂ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s t : ℕ → X → ℕ)
    (hmono_s : ∀ x : X, Monotone fun K => s K x)
    (hmono_t : ∀ x : X, Monotone fun K => t K x)
    (hopen_s : ∀ (K M : ℕ), IsOpen {x : X | M < s K x})
    (hopen_t : ∀ (K M : ℕ), IsOpen {x : X | M < t K x})
    (hpt_s : ∀ (x : X) (M : ℕ), ∃ K, M < s K x)
    (hpt_t : ∀ (x : X) (M : ℕ), ∃ K, M < t K x) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < s K x ∧ M < t K x := by
  intro M;
  have := uniform_of_pointwise s hmono_s hopen_s hpt_s M;
  exact Exists.elim this fun K hK => by rcases uniform_of_pointwise t hmono_t hopen_t hpt_t M with ⟨ L, hL ⟩ ; exact ⟨ Max.max K L, fun x => ⟨ lt_of_lt_of_le ( hK x ) ( hmono_s x ( le_max_left _ _ ) ), lt_of_lt_of_le ( hL x ) ( hmono_t x ( le_max_right _ _ ) ) ⟩ ⟩ ;

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Lemma52
   ###################################################################### -/
section
/-!
# Lemma 5.2 / 5.3 / Corollary 5.4 in concrete `e_j` (degree-function) form

This file assembles the **degree-growth** results of Section 5 in their concrete form,
built on the *arithmetic* formal Gauss map of `RequestProject.QPCF.Lemma51`.

The paper's formal partial quotients `af_j = ⌊Gᵏf⌋` are computed with the **arithmetic**
Gauss map: the floor rounds the rational constant term to an integer.  Its degree
`e_j = deg af_j` (as a quasi-polynomial in `n`) equals `-order` of the arithmetic floor of
the `j`-th iterate.  We package:

* `afloorG` / `afractG` / `agaussG` — the arithmetic floor / fractional part / Gauss map
  defined for **all** Laurent series (extending `RequestProject.QPCF.Lemma51.afract`, which
  is only correct in the rational-constant phase `order ≥ 0`, by additionally stripping the
  polynomial part `truncLT 0`).
* `edeg f j` — the degree `e_j` of the `j`-th arithmetic formal partial quotient.
* `lemma_5_2` — **Lemma 5.2 (pointwise degree growth)**: for irrational `f`, the partial
  sums `∑_{j<K} e_j` exceed every bound.  The connection to irrationality goes through
  Lemma 5.1 (`lemma_5_1`, the run bound): a rational-constant phase is exhausted after
  finitely many steps, so positive-degree partial quotients occur infinitely often.
* `lemma_5_3` / `corollary_5_4` — **Lemma 5.3 / Corollary 5.4 (uniform degree growth)**:
  the compactness upgrade (via `uniform_of_pointwise` / `uniform_of_pointwise₂`) of the
  pointwise statement over a compact parameter space `X` (the paper's `Ẑ`), for the
  concrete `e_j` degree functions of a family, given that each `e_j` is locally constant on
  `X` (the paper's quasi-polynomial / residue-class dependence).
-/

namespace QPCF

open HahnSeries LaurentSeries GaussStructure
open scoped Classical

/-! ## The arithmetic Gauss map for arbitrary Laurent series -/

/-- The **arithmetic formal floor** on `Q((t))`, defined for all series: keep the
polynomial part (exponents `< 0`) and round the rational constant term to `⌊F.coeff 0⌋`.
In the rational-constant phase (`order ≥ 0`) it reduces to `C ⌊F.coeff 0⌋`. -/
noncomputable def afloorG (F : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (0 : ℤ) F + HahnSeries.C (⌊F.coeff 0⌋ : ℚ)

/-- The **arithmetic fractional part** `{F} = F - ⌊F⌋`. -/
noncomputable def afractG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - afloorG F

/-- The **arithmetic Gauss map** `G(F) = 1/{F}`, defined for all series. -/
noncomputable def agaussG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (afractG F)⁻¹

/-- The `j`-th arithmetic formal partial-quotient degree `e_j = deg af_j` (`= -order` of
the arithmetic floor of the `j`-th iterate; `0` when that floor is a constant). -/
noncomputable def edeg (f : ℚ⸨X⸩) (j : ℕ) : ℕ :=
  (- (afloorG (agaussG^[j] f)).order).toNat

/-- Partial sums `∑_{j<K} e_j` of the degree function. -/
noncomputable def edegSum (f : ℚ⸨X⸩) (K : ℕ) : ℕ := ∑ j ∈ Finset.range K, edeg f j

/-! ## Bridging to the rational-constant-phase arithmetic Gauss map of `Lemma51` -/

theorem truncLT0_eq_zero_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    HahnSeries.truncLT (0 : ℤ) F = 0 := by
      ext; simp [truncLT];
      exact fun hx => HahnSeries.coeff_eq_zero_of_lt_order ( lt_of_lt_of_le hx h )

theorem afloorG_eq_C_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    afloorG F = HahnSeries.C (⌊F.coeff 0⌋ : ℚ) := by
      unfold afloorG;
      rw [ truncLT0_eq_zero_of_order_nonneg h, zero_add ]

theorem afractG_eq_afract_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    afractG F = afract F := by
      unfold QPCF.afractG QPCF.afract;
      rw [ afloorG_eq_C_of_order_nonneg h ]

theorem agaussG_eq_agauss_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    agaussG F = agauss F := by
      convert congr_arg _ ( afractG_eq_afract_of_order_nonneg h ) using 1

/-
The fractional part is the inverse of the Gauss image (both are `0` when `{F} = 0`).
-/
theorem afractG_eq_inv_agaussG (F : ℚ⸨X⸩) : afractG F = (agaussG F)⁻¹ := by
  rw [ show agaussG F = ( afractG F ) ⁻¹ from rfl, inv_inv ]

theorem afloorG_add_afractG (F : ℚ⸨X⸩) : afloorG F + afractG F = F := by
  simp [afractG]

/-! ## Rationality is inherited backwards through the arithmetic Gauss map -/

/-
The arithmetic floor is a rational function (a Laurent polynomial plus a constant).
-/
theorem isRat_afloorG (F : ℚ⸨X⸩) : IsRat (afloorG F) := by
  convert IsRat.add ?_ ?_ using 1;
  · convert isRat_of_support_finite _;
    convert Set.Finite.subset ( Set.finite_Icc ( F.order ) 0 ) _;
    intro x hx; simp_all +decide [ HahnSeries.order_le_of_coeff_ne_zero ] ;
    linarith;
  · convert isRat_single 0 ( ⌊F.coeff 0⌋ : ℚ ) using 1

/-
If `G(F)` is rational then so is `F` (`F = ⌊F⌋ + {F}` and `{F} = G(F)⁻¹`).
-/
theorem isRat_of_agaussG {F : ℚ⸨X⸩} (h : IsRat (agaussG F)) : IsRat F := by
  rw [ show F = afloorG F + afractG F from ?_ ];
  · convert IsRat.add ( isRat_afloorG F ) ( IsRat.inv h ) using 1;
    rw [ afractG_eq_inv_agaussG ];
  · exact (afloorG_add_afractG F).symm

/-
Rationality of any iterate of the arithmetic Gauss map forces rationality of `f`.
-/
theorem isRat_of_agaussG_iterate : ∀ (j : ℕ) {f : ℚ⸨X⸩},
    IsRat (agaussG^[j] f) → IsRat f := by
      intro j f; induction' j with j ih generalizing f <;> simp_all +decide [ Function.iterate_succ_apply' ] ;
      exact fun h => ih <| isRat_of_agaussG h

/-! ## The degree function and negative order -/

/-
On the rational-constant phase the arithmetic floor is a constant, so degree `0`.
-/
theorem afloorG_order_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) :
    (afloorG F).order = 0 := by
      by_contra h_contra;
      obtain ⟨q, hq⟩ : ∃ q : ℚ, afloorG F = HahnSeries.C q := by
        exact ⟨ _, afloorG_eq_C_of_order_nonneg h ⟩;
      grind +suggestions

/-
On the negative-order phase the arithmetic floor keeps the leading (most-negative)
term, so its order equals that of `F`.
-/
theorem afloorG_order_of_order_neg {F : ℚ⸨X⸩} (h : F.order < 0) :
    (afloorG F).order = F.order := by
      by_contra h_contra;
      convert h_contra <| le_antisymm _ _;
      · apply HahnSeries.order_le_of_coeff_ne_zero;
        simp_all +decide [ afloorG ];
        erw [ HahnSeries.coeff_single ] ; aesop;
      · rw [ HahnSeries.le_order_iff_forall ];
        · intro j hj;
          unfold afloorG;
          rw [ HahnSeries.coeff_add, HahnSeries.coeff_truncLT ];
          grind +suggestions;
        · intro H; simp_all +decide [ afloorG ] ;
          replace H := congr_arg ( fun f => f.coeff ( F.order ) ) H ; simp_all +decide [ HahnSeries.coeff_truncLT ];
          rw [ show ( ⌊F.coeff 0⌋ : LaurentSeries ℚ ).coeff ( order F ) = 0 from _ ] at H;
          · simp_all +decide;
          · erw [ HahnSeries.coeff_single ] ; aesop

/-
**A partial quotient has positive degree iff the corresponding iterate has negative
`t`-adic order.**
-/
theorem edeg_pos_iff {f : ℚ⸨X⸩} {j : ℕ} :
    0 < edeg f j ↔ (agaussG^[j] f).order < 0 := by
      unfold edeg; by_cases h : 0 ≤ ( agaussG^[j] f ).order <;> simp_all +decide [ afloorG_order_of_order_neg, afloorG_order_of_order_nonneg ] ;

/-! ## Lemma 5.1 without the (unused) positivity hypothesis -/

/-
**Lemma 5.1 (run bound), positivity-free restatement.**  From any rational-constant
phase with nonzero tail, finitely many Gauss steps reach a negative-order iterate.
-/
theorem lemma_5_1' {F : ℚ⸨X⸩} (hord : 0 ≤ F.order)
    (htail : F - HahnSeries.C (F.coeff 0) ≠ 0) :
    ∃ L : ℕ, (agauss^[L] F).order < 0 := by
      obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, (∀ j < L₁, Int.fract (ratGauss^[j] (F.coeff 0)) ≠ 0) ∧ Int.fract (ratGauss^[L₁] (F.coeff 0)) = 0 := by
        exact ⟨ Nat.find ( ratGauss_exhausts ( F.coeff 0 ) ), fun j hj => Nat.find_min ( ratGauss_exhausts ( F.coeff 0 ) ) hj, Nat.find_spec ( ratGauss_exhausts ( F.coeff 0 ) ) ⟩;
      use L₁ + 1;
      have := agauss_iterate_invariant hord htail L₁ hL₁.1; simp_all +decide [ Function.iterate_succ_apply' ] ;
      apply agauss_terminal this.1 this.2.1; aesop;

/-
**Matching the two Gauss maps along a run that stays in the rational-constant phase.**
If every iterate from index `N` on has nonnegative order, then from `N` on the general
arithmetic Gauss map `agaussG` agrees with the rational-constant-phase map `agauss`.
-/
theorem agaussG_iterate_eq_agauss {f : ℚ⸨X⸩} {N : ℕ}
    (hge : ∀ j, N ≤ j → 0 ≤ (agaussG^[j] f).order) :
    ∀ L : ℕ, agaussG^[N + L] f = agauss^[L] (agaussG^[N] f) := by
      intro L
      induction' L with L ih;
      · rfl;
      · rw [ Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply' ];
        rw [ ← ih, agaussG_eq_agauss_of_order_nonneg ( hge _ ( Nat.le_add_right _ _ ) ) ]

/-! ## Lemma 5.2 (pointwise degree growth) -/

/-
**The run bound ⇒ infinitely many positive-degree partial quotients.**  For an
irrational `f`, there are arbitrarily large depths `j` with `e_j > 0`.
-/
theorem edeg_infinitely_pos {f : ℚ⸨X⸩} (hf : ¬ IsRat f) :
    ∀ N : ℕ, ∃ j, N ≤ j ∧ 0 < edeg f j := by
      contrapose! hf with h;
      -- By definition of `edeg`, if `edeg f j ≤ 0` for all `j ≥ N`, then `(agaussG^[j] f).order ≥ 0` for all `j ≥ N`.
      obtain ⟨N, hN⟩ := h
      have hge : ∀ j, N ≤ j → 0 ≤ (agaussG^[j] f).order := by
        intro j hj; specialize hN j hj; contrapose! hN; simp_all +decide [ edeg ] ;
        rw [ afloorG_order_of_order_neg ] <;> aesop;
      by_cases htail : (agaussG^[N] f - HahnSeries.C ((agaussG^[N] f).coeff 0)) = 0;
      · refine' isRat_of_agaussG_iterate N _;
        rw [ sub_eq_zero.mp htail ];
        convert isRat_single 0 ( ( agaussG^[N] f |> HahnSeries.coeff ) 0 ) using 1;
      · obtain ⟨ L, hL ⟩ := lemma_5_1' ( hge N le_rfl ) htail;
        have := agaussG_iterate_eq_agauss hge L;
        grind

/-- **Lemma 5.2 (Pointwise degree growth).**  For an irrational `f ∈ Q((t))`, the total
degree `∑_{j<K} e_j` of the first `K` formal partial quotients exceeds every bound. -/
theorem lemma_5_2 {f : ℚ⸨X⸩} (hf : ¬ IsRat f) :
    ∀ M : ℕ, ∃ K : ℕ, M < edegSum f K :=
  partialSum_tendsto_of_infinitely_pos (edeg f) (edeg_infinitely_pos hf)

/-! ## Lemma 5.3 / Corollary 5.4 (uniform degree growth) -/

theorem edegSum_mono (f : ℚ⸨X⸩) : Monotone (edegSum f) := by
  exact fun a b hab => Finset.sum_le_sum_of_subset ( Finset.range_mono hab )

/-
Local constancy of the partial sums follows from local constancy of each `e_j`.
-/
theorem edegSum_isLocallyConstant {X : Type*} [TopologicalSpace X]
    (F : X → ℚ⸨X⸩) (hlc : ∀ j, IsLocallyConstant (fun x => edeg (F x) j)) (K : ℕ) :
    IsLocallyConstant (fun x => edegSum (F x) K) := by
      induction' K with K ih;
      · exact IsLocallyConstant.const 0;
      · convert ih.add ( hlc K ) using 1;
        exact funext fun x => Finset.sum_range_succ _ _

/-
**Lemma 5.3 (Uniform degree growth).**  Over a compact parameter space `X`, if every
`F x` is irrational and each degree function `x ↦ e_j(F x)` is locally constant (the
paper's quasi-polynomial / residue-class dependence over `Ẑ`), then the degree growth is
uniform: for every `M` a single depth `K` works for all `x`.
-/
theorem lemma_5_3 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → ℚ⸨X⸩) (hirr : ∀ x, ¬ IsRat (F x))
    (hlc : ∀ j, IsLocallyConstant (fun x => edeg (F x) j)) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < edegSum (F x) K := by
      have := @uniform_of_pointwise X;
      contrapose! this;
      refine' ⟨ inferInstance, inferInstance, fun K x => edegSum ( F x ) K, _, _, _, _ ⟩ <;> simp_all +decide [ Monotone ];
      · exact fun x a b hab => Finset.sum_le_sum_of_subset ( Finset.range_mono hab );
      · intro K M; specialize hlc; have := edegSum_isLocallyConstant F hlc K; simp_all +decide [ IsLocallyConstant ] ;
        exact this _;
      · exact fun x M => lemma_5_2 ( hirr x ) M

/-
**Corollary 5.4 (Uniform simultaneous degree growth for two families).**
-/
theorem corollary_5_4 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F G : X → ℚ⸨X⸩) (hF : ∀ x, ¬ IsRat (F x)) (hG : ∀ x, ¬ IsRat (G x))
    (hlcF : ∀ j, IsLocallyConstant (fun x => edeg (F x) j))
    (hlcG : ∀ j, IsLocallyConstant (fun x => edeg (G x) j)) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, M < edegSum (F x) K ∧ M < edegSum (G x) K := by
      intro M;
      have := lemma_5_3 F hF hlcF M; ( have := lemma_5_3 G hG hlcG M; (
      obtain ⟨ K₁, hK₁ ⟩ := ‹∃ K, ∀ x, M < edegSum ( F x ) K›; obtain ⟨ K₂, hK₂ ⟩ := ‹∃ K, ∀ x, M < edegSum ( G x ) K›; use Max.max K₁ K₂; intro x; exact ⟨ lt_of_lt_of_le ( hK₁ x ) ( edegSum_mono ( F x ) ( le_max_left _ _ ) ), lt_of_lt_of_le ( hK₂ x ) ( edegSum_mono ( G x ) ( le_max_right _ _ ) ) ⟩ ; ) )

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.AsymEquiv
   ###################################################################### -/
section
open Filter Topology

/-!
# Asymptotic equivalence of sequences (Section 4.2)

This file formalizes the asymptotic-equivalence relation of Section 4.2 and proves that
it is a congruence on polynomially bounded sequences (Lemma 4.3).

* `Negligible a`: `aₙ = o(n^{-k})` for all `k > 0`, i.e. `nᵏ · aₙ → 0` for every `k`.
* `PolyBounded a`: `|aₙ| ≤ C · n^d` for large `n` and some `C, d`.
* `AsymEquiv a b`: `aₙ - bₙ` is negligible (`∼` in the paper).
* `AsymEquiv.equivalence`: `∼` is an equivalence relation.
* `Negligible.add`, `Negligible.mul_polyBounded`: the negligible sequences form an ideal
  of the ring of polynomially bounded sequences.
* `asymEquiv_add` and `asymEquiv_mul` (**Lemma 4.3**): `∼` is a congruence for pointwise
  addition and multiplication.
-/

namespace QPCF

/-- A sequence is *negligible* if `nᵏ · aₙ → 0` for every `k` (i.e. `aₙ = o(n^{-k})` for
all `k`). -/
def Negligible (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ k * a n) atTop (nhds 0)

/-- A sequence is *polynomially bounded* if `|aₙ| ≤ C · n^d` for large `n`. -/
def PolyBounded (a : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ᶠ n : ℕ in atTop, |a n| ≤ C * (n : ℝ) ^ d

/-- **Asymptotic equivalence (`∼`).**  Two sequences are equivalent when their difference
is negligible. -/
def AsymEquiv (a b : ℕ → ℝ) : Prop := Negligible (fun n => a n - b n)

/-- The zero sequence is negligible. -/
theorem Negligible.zero : Negligible (fun _ => (0 : ℝ)) := by
  intro k; simp

/-
Negligible sequences are closed under addition.
-/
theorem Negligible.add {a b : ℕ → ℝ} (ha : Negligible a) (hb : Negligible b) :
    Negligible (fun n => a n + b n) := by
  exact fun k => by simpa [ mul_add ] using Filter.Tendsto.add ( ha k ) ( hb k ) ;

/-
Negligible sequences are closed under negation.
-/
theorem Negligible.neg {a : ℕ → ℝ} (ha : Negligible a) :
    Negligible (fun n => - a n) := by
  exact fun k => by simpa using ha k |> Filter.Tendsto.neg;

/-
A negligible sequence times a polynomially bounded sequence is negligible (the
ideal property).
-/
theorem Negligible.mul_polyBounded {a b : ℕ → ℝ}
    (ha : Negligible a) (hb : PolyBounded b) :
    Negligible (fun n => a n * b n) := by
  intro k
  obtain ⟨C, d, hC⟩ := hb
  have h_bound : ∀ᶠ n in atTop, |n ^ k * (a n * b n)| ≤ C * |n ^ (k + d) * a n| := by
    filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' ; ring_nf at * ; simp_all +decide [ abs_mul, mul_comm, mul_left_comm ];
    nlinarith [ show 0 ≤ |a n| * ( n ^ k : ℝ ) by positivity ];
  exact squeeze_zero_norm' h_bound ( by simpa using Filter.Tendsto.const_mul C ( ha ( k + d ) |> Filter.Tendsto.abs ) )

/-
Constant sequences are polynomially bounded.
-/
theorem PolyBounded.const (r : ℝ) : PolyBounded (fun _ => r) := by
  exact ⟨ |r|, 0, by norm_num ⟩

/-
Polynomially bounded sequences are closed under negation.
-/
theorem PolyBounded.neg {a : ℕ → ℝ} (ha : PolyBounded a) :
    PolyBounded (fun n => - a n) := by
  obtain ⟨ C, d, h ⟩ := ha; exact ⟨ C, d, by filter_upwards [ h ] with n hn using by simpa using hn ⟩ ;

/-
Polynomially bounded sequences are closed under addition.
-/
theorem PolyBounded.add {a b : ℕ → ℝ} (ha : PolyBounded a) (hb : PolyBounded b) :
    PolyBounded (fun n => a n + b n) := by
  obtain ⟨ C₁, d₁, hC₁ ⟩ := ha;
  obtain ⟨ C₂, d₂, hC₂ ⟩ := hb;
  refine' ⟨ |C₁| + |C₂|, Max.max d₁ d₂, _ ⟩;
  filter_upwards [ hC₁, hC₂, Filter.eventually_ge_atTop 1 ] with n hn₁ hn₂ hn₃ using by rw [ abs_le ] ; constructor <;> cases abs_cases C₁ <;> cases abs_cases C₂ <;> nlinarith [ abs_le.mp hn₁, abs_le.mp hn₂, pow_pos ( by positivity : 0 < ( n : ℝ ) ) d₁, pow_pos ( by positivity : 0 < ( n : ℝ ) ) d₂, pow_le_pow_right₀ ( by norm_cast : ( 1 :ℝ ) ≤ n ) ( le_max_left d₁ d₂ ), pow_le_pow_right₀ ( by norm_cast : ( 1 :ℝ ) ≤ n ) ( le_max_right d₁ d₂ ) ] ;

/-
Polynomially bounded sequences are closed under multiplication.  Together with the
previous lemmas this makes the polynomially bounded sequences a commutative ring
(Section 4.2).
-/
theorem PolyBounded.mul {a b : ℕ → ℝ} (ha : PolyBounded a) (hb : PolyBounded b) :
    PolyBounded (fun n => a n * b n) := by
  obtain ⟨ C₁, d₁, h₁ ⟩ := ha
  obtain ⟨ C₂, d₂, h₂ ⟩ := hb
  use C₁ * C₂, d₁ + d₂;
  filter_upwards [ h₁, h₂ ] with n hn₁ hn₂ using by rw [ abs_mul ] ; convert mul_le_mul hn₁ hn₂ ( by positivity ) ( by nlinarith [ abs_nonneg ( a n ), abs_nonneg ( b n ), show ( 0 :ℝ ) ≤ n ^ d₁ by positivity, show ( 0 :ℝ ) ≤ n ^ d₂ by positivity ] ) using 1 ; ring;

/-
Every negligible sequence is polynomially bounded, so the negligible sequences
form an ideal `m` inside the ring of polynomially bounded sequences (Section 4.2).
-/
theorem Negligible.polyBounded {a : ℕ → ℝ} (ha : Negligible a) : PolyBounded a := by
  obtain ⟨ C, hC ⟩ := Metric.tendsto_atTop.mp ( ha 0 ) 1 zero_lt_one;
  exact ⟨ 1, 0, Filter.eventually_atTop.mpr ⟨ C, fun n hn => by simpa using le_of_lt ( hC n hn ) ⟩ ⟩

/-- Asymptotic equivalence is reflexive. -/
theorem AsymEquiv.refl (a : ℕ → ℝ) : AsymEquiv a a := by
  simpa [AsymEquiv] using Negligible.zero

/-
Asymptotic equivalence is symmetric.
-/
theorem AsymEquiv.symm {a b : ℕ → ℝ} (h : AsymEquiv a b) : AsymEquiv b a := by
  intro k;
  simpa [ mul_sub ] using h k |> Filter.Tendsto.neg

/-
Asymptotic equivalence is transitive.
-/
theorem AsymEquiv.trans {a b c : ℕ → ℝ}
    (hab : AsymEquiv a b) (hbc : AsymEquiv b c) : AsymEquiv a c := by
  intro k; convert Filter.Tendsto.add ( hab k ) ( hbc k ) using 2 ; ring;
  norm_num

/-- `∼` is an equivalence relation. -/
theorem AsymEquiv.equivalence : Equivalence AsymEquiv :=
  ⟨AsymEquiv.refl, fun {_ _} => AsymEquiv.symm, fun {_ _ _} => AsymEquiv.trans⟩

/-
**Lemma 4.3 (addition).**  Asymptotic equivalence is a congruence for pointwise
addition.
-/
theorem asymEquiv_add {a a' b b' : ℕ → ℝ}
    (ha : AsymEquiv a a') (hb : AsymEquiv b b') :
    AsymEquiv (fun n => a n + b n) (fun n => a' n + b' n) := by
  have := ha.add hb;
  exact fun k => by simpa [ add_sub_add_comm ] using this k;

/-
**Lemma 4.3 (multiplication).**  Asymptotic equivalence is a congruence for pointwise
multiplication of polynomially bounded sequences.
-/
theorem asymEquiv_mul {a a' b b' : ℕ → ℝ}
    (ha_bd : PolyBounded a) (hb'_bd : PolyBounded b')
    (ha : AsymEquiv a a') (hb : AsymEquiv b b') :
    AsymEquiv (fun n => a n * b n) (fun n => a' n * b' n) := by
  intro k;
  have h1 := Negligible.mul_polyBounded hb ha_bd;
  convert Tendsto.add ( h1 k ) ( Negligible.mul_polyBounded ha hb'_bd k ) using 2 ; ring;
  norm_num

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Governing
   ###################################################################### -/
section
/-!
# Poincaré governance by a Laurent series (Section 3.1)

This file builds the analytic bridge underlying the main isomorphism theorem in the
*constant-family* case (the case where the governing family of Section 3.4 is constant on
`Ẑ`, i.e. governance by a single Laurent series — which already covers the paper's
headline examples `Rₙ`, `cos(1/n)`, `(1+t)^α`).

A real sequence `(aₙ)` is **governed** by a formal Laurent series `f ∈ Q((t))` if, for
every truncation order `N`, the difference between `aₙ` and the finite Poincaré sum
`∑_{k ≤ N} f_k n^{-k}` is `O(n^{-(N+1)})` (Definition 3.1).

The main results proved here (constant case):

* governance is closed under `+`, `*`, `neg` and contains `0`, `1`;
* the governing series is **unique** (`Governs.unique`);
* asymptotically equivalent sequences have the same governing series and conversely
  (`Governs.congr`, `Governs.asymEquiv_of_eq`);
* **every** Laurent series governs some sequence (`Governs.exists`, the realizability /
  surjectivity ingredient, via a Borel-type diagonal truncation).

These assemble in `RequestProject/QPCF/GoverningIso.lean` into a ring isomorphism
`S₁/∼ ≅ Q((t))`.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-- `BigOpow g e` means `g n = O(n^e)` as `n → ∞` (with `e : ℤ`). -/
def BigOpow (g : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |g n| ≤ C * (n : ℝ) ^ e

/-- The finite Poincaré partial sum `∑_{k ≤ N} f_k · n^{-k}` of a Laurent series `f`. -/
noncomputable def pval (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) : ℝ :=
  ∑ᶠ (k : ℤ) (_ : k ≤ N), (f.coeff k : ℝ) * (n : ℝ) ^ (-k)

/-- **Definition 3.1 (Poincaré governance).**  `(aₙ)` is governed by `f ∈ Q((t))` if for
every order `N`, `aₙ - ∑_{k ≤ N} f_k n^{-k} = O(n^{-(N+1)})`. -/
def Governs (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval f N n) (-(N + 1))

/-! ## `BigOpow` basics -/

theorem BigOpow.mono {g : ℕ → ℝ} {e e' : ℤ} (h : BigOpow g e) (hee : e ≤ e') :
    BigOpow g e' := by
  obtain ⟨ C, hC ⟩ := h;
  use Max.max C 1;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' using le_trans hn ( mul_le_mul ( le_max_left _ _ ) ( zpow_le_zpow_right₀ ( mod_cast hn' ) hee ) ( by positivity ) ( by positivity ) )

theorem BigOpow.add {g h : ℕ → ℝ} {e : ℤ} (hg : BigOpow g e) (hh : BigOpow h e) :
    BigOpow (fun n => g n + h n) e := by
  obtain ⟨ C₁, hC₁ ⟩ := hg; obtain ⟨ C₂, hC₂ ⟩ := hh; use C₁ + C₂; filter_upwards [ hC₁, hC₂ ] with n hn hn' using by rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp hn, abs_le.mp hn' ] ;

/-
Products of `BigOpow` sequences add exponents.
-/
theorem BigOpow.mul {g h : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hg : BigOpow g e₁) (hh : BigOpow h e₂) :
    BigOpow (fun n => g n * h n) (e₁ + e₂) := by
  obtain ⟨ C₁, hC₁ ⟩ := hg
  obtain ⟨ C₂, hC₂ ⟩ := hh
  use C₁ * C₂;
  filter_upwards [ hC₁, hC₂, Filter.eventually_gt_atTop 0 ] with n hn₁ hn₂ hn₃ using by rw [ abs_mul ] ; convert mul_le_mul hn₁ hn₂ ( by positivity ) ( by exact le_trans ( by positivity ) hn₁ ) using 1 ; rw [ zpow_add₀ ( by positivity ) ] ; ring;

/-
A `BigOpow g e` sequence is polynomially bounded.
-/
theorem BigOpow.polyBounded {g : ℕ → ℝ} {e : ℤ} (h : BigOpow g e) : PolyBounded g := by
  obtain ⟨ C, hC ⟩ := h;
  refine' ⟨ Max.max C 0, Int.toNat e, _ ⟩;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn';
  refine' le_trans hn ( mul_le_mul _ _ _ _ );
  · norm_num;
  · rcases e with ( _ | e ) <;> norm_num at *;
    exact inv_le_one_of_one_le₀ <| mod_cast Nat.one_le_pow _ _ hn';
  · positivity;
  · positivity

/-
`Negligible a` is exactly `O(n^{-k})` for all `k`.
-/
theorem negligible_iff_bigOpow {a : ℕ → ℝ} :
    Negligible a ↔ ∀ k : ℤ, BigOpow a (-k) := by
  constructor;
  · intro ha k;
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) ≥ k := by
      exact ⟨ Int.toNat k, Int.self_le_toNat k ⟩;
    have h_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |a n| ≤ C * (n : ℝ) ^ (-(m : ℤ)) := by
      obtain ⟨ C, hC ⟩ := Metric.tendsto_atTop.mp ( ha m ) 1 zero_lt_one;
      use 1; filter_upwards [ Filter.eventually_ge_atTop C, Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_neg, mul_comm ];
      rw [ inv_eq_one_div, le_div_iff₀ ] <;> first | positivity | linarith [ hC n hn ] ;
    exact BigOpow.mono h_bound ( by linarith );
  · intro h k;
    obtain ⟨ C, hC ⟩ := h ( k + 1 );
    refine' squeeze_zero_norm' _ _;
    use fun n => C * ( n : ℝ ) ^ ( - ( k + 1 ) : ℤ ) * ( n : ℝ ) ^ k;
    · filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' using by simpa [ mul_comm, abs_mul, abs_of_nonneg ( by positivity : 0 ≤ ( n : ℝ ) ^ k ) ] using mul_le_mul_of_nonneg_left hn ( by positivity : 0 ≤ ( n : ℝ ) ^ k ) ;
    · norm_num [ zpow_add₀, zpow_neg ];
      norm_num [ zpow_add₀, zpow_neg, mul_assoc ];
      norm_num [ ← zpow_natCast, ← zpow_add' ];
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-! ## `pval` basics -/

/-- The summand defining `pval` has finite support (bounded below by the order, above
by `N`). -/
theorem pval_support_finite (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    (Function.support
      (fun k : ℤ => if k ≤ N then (f.coeff k : ℝ) * (n : ℝ) ^ (-k) else 0)).Finite := by
  apply Set.Finite.subset (Set.finite_Icc f.order N)
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  split_ifs at hk with h
  · refine ⟨?_, h⟩
    by_contra hlt
    push_neg at hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt] at hk
    simp at hk
  · simp at hk

@[simp] theorem pval_zero (N : ℤ) (n : ℕ) : pval (0 : ℚ⸨X⸩) N n = 0 := by
  unfold QPCF.pval; norm_num;

theorem pval_add (f g : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval (f + g) N n = pval f N n + pval g N n := by
  convert finsum_add_distrib _ _;
  · unfold pval; simp +decide [ add_mul ] ;
    rw [ finsum_congr ];
    intro x; by_cases hx : x ≤ N <;> simp +decide [ hx ] ;
  · convert pval_support_finite f N n;
    split_ifs <;> simp +decide [ * ];
  · convert pval_support_finite g N n;
    split_ifs <;> simp +decide [ * ]

theorem pval_neg (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval (-f) N n = - pval f N n := by
  unfold pval
  simp [mul_neg] at *;
  rw [ ← finsum_neg_distrib ];
  congr! 2 with k ; by_cases hk : k ≤ N <;> simp +decide [ hk ]

/-
For each fixed order `N`, the Poincaré partial sum is polynomially bounded in `n`.
-/
theorem pval_polyBounded (f : ℚ⸨X⸩) (N : ℤ) : PolyBounded (fun n => pval f N n) := by
  -- For each fixed order `N`, the Poincaré partial sum is polynomially bounded in `n`.
  have h_pval_polyBounded : ∀ N : ℤ, ∃ C d, ∀ n ≥ 1, |pval f N n| ≤ C * n ^ d := by
    intro N
    have h_sum_finite : ∀ n ≥ 1, |pval f N n| ≤ ∑ k ∈ Finset.Icc (f.order) N, |(f.coeff k : ℝ)| * (n : ℝ) ^ (-k) := by
      intro n hn
      have h_sum_finite : pval f N n = ∑ k ∈ Finset.Icc (f.order) N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
        convert finsum_mem_finset_eq_sum _ _ using 2;
        unfold pval;
        congr! 1;
        ext k; by_cases hk : k ≤ N <;> by_cases hk' : order f ≤ k <;> simp +decide [ hk, hk' ] ;
        exact Or.inl <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
      exact h_sum_finite ▸ le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun _ _ => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ n ^ ( -_ : ℤ ) ) ] );
    use ∑ k ∈ Finset.Icc ( f.order ) N, |( f.coeff k : ℝ )|, -f.order |> Int.toNat;
    intro n hn; refine le_trans ( h_sum_finite n hn ) ?_; rw [ Finset.sum_mul _ _ _ ] ; refine Finset.sum_le_sum fun k hk => ?_; gcongr;
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le ( Nat.one_le_cast.mpr hn ) ( show ( -k : ℝ ) ≤ ( -order f |> Int.toNat ) by exact_mod_cast by linarith [ Finset.mem_Icc.mp hk, Int.self_le_toNat ( -order f ) ] );
  exact h_pval_polyBounded N |> fun ⟨ C, d, hC ⟩ => ⟨ C, d, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => hC n hn ⟩ ⟩

/-
The Poincaré partial sum written as a finite `Finset.Icc` sum.
-/
theorem pval_eq_finset_sum (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    pval f N n = ∑ k ∈ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
  unfold QPCF.pval;
  convert finsum_mem_finset_eq_sum _ _ using 2;
  ext; by_cases hk : order f ≤ ‹ℤ› <;> by_cases hk' : ‹ℤ› ≤ N <;> simp +decide [ hk, hk' ] ;
  exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_not_ge hk

/-
Sharp polynomial bound: `pval f N n = O(n^{-order f})`.
-/
theorem pval_bigOpow (f : ℚ⸨X⸩) (N : ℤ) : BigOpow (fun n => pval f N n) (-f.order) := by
  refine' ⟨ ∑ k ∈ Finset.Icc f.order N, |( f.coeff k : ℝ )|, _ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using by rw [ pval_eq_finset_sum ] ; exact le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( by rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_le_sum fun k hk => by rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0:ℝ ) ≤ n ^ ( -k ) ) ] ; exact mul_le_mul_of_nonneg_left ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk ] ) ) ( by positivity ) ) ;

/-
The core algebraic estimate behind `Governs.mul`: the product of two truncated
Poincaré sums (to a large order `M`) agrees with the truncated product to order `N`,
up to `O(n^{-(N+1)})`.
-/
theorem pval_mul_sub_bigOpow (f g : ℚ⸨X⸩) (N M : ℤ)
    (hM1 : N ≤ M) (hM2 : N - f.order ≤ M) (hM3 : N - g.order ≤ M) :
    BigOpow (fun n => pval f M n * pval g M n - pval (f * g) N n) (-(N + 1)) := by
  have h_diff : ∀ n : ℕ, n ≥ 1 → pval f M n * pval g M n - pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j > N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
    intro n hn;
    have h_diff : pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j ≤ N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
      rw [ pval_eq_finset_sum ];
      have h_coeff : ∀ k ∈ Finset.Icc (order (f * g)) N, (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i : ℚ) * (g.coeff j : ℚ) else 0 := by
        intro k hk
        have h_coeff : (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i : ℚ) * (g.coeff j : ℚ) else 0 := by
          have h_support : ∀ i j : ℤ, i + j = k → (f.coeff i : ℚ) * (g.coeff j : ℚ) ≠ 0 → i ∈ Finset.Icc (order f) M ∧ j ∈ Finset.Icc (order g) M := by
            intros i j hij h_nonzero
            have h_i : order f ≤ i := by
              exact le_of_not_gt fun hi => by rw [ HahnSeries.coeff_eq_zero_of_lt_order hi ] at h_nonzero; aesop;
            have h_j : order g ≤ j := by
              exact HahnSeries.order_le_of_coeff_ne_zero ( by aesop )
            have h_i_le_M : i ≤ M := by
              linarith [ Finset.mem_Icc.mp hk ]
            have h_j_le_M : j ≤ M := by
              linarith [ Finset.mem_Icc.mp hk ]
            exact ⟨Finset.mem_Icc.mpr ⟨h_i, h_i_le_M⟩, Finset.mem_Icc.mpr ⟨h_j, h_j_le_M⟩⟩
          rw [ ← Finset.sum_product' ];
          rw [ ← Finset.sum_filter ];
          refine' Finset.sum_subset _ _ <;> simp_all +decide [ Finset.subset_iff ];
          · exact fun i j hi hj hij => h_support i j hij hi hj;
          · tauto;
        exact h_coeff;
      rw [ Finset.sum_congr rfl fun k hk => by rw [ h_coeff k hk ] ];
      simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum ];
      rw [ Finset.sum_comm, Finset.sum_congr rfl ];
      intro i hi; rw [ Finset.sum_comm ] ; refine' Finset.sum_congr rfl fun j hj => _ ; split_ifs <;> simp_all +decide [ zpow_add₀, zpow_neg ] ;
      · rw [ Finset.sum_eq_single ( i + j ) ] <;> simp_all +decide [ zpow_add₀, zpow_neg ];
        · exact Or.inl ( by rw [ ← zpow_neg ] ; ring );
        · exact fun k hk₁ hk₂ hk₃ => Or.inl fun hk₄ => False.elim <| hk₃ <| hk₄.symm;
        · intro h; contrapose! h; simp_all +decide [ order_mul ] ;
          have h_order : order (f * g) ≤ order f + order g := by
            by_cases hf : f = 0 <;> by_cases hg : g = 0 <;> simp_all +decide [ order_mul ];
          linarith;
      · exact Finset.sum_eq_zero fun x hx => by rw [ if_neg ( by linarith [ Finset.mem_Icc.mp hx ] ) ] ; ring;
    rw [ h_diff, pval_eq_finset_sum, pval_eq_finset_sum ];
    simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum, mul_assoc, mul_left_comm, zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ];
    rw [ ← Finset.sum_sub_distrib ] ; congr ; ext i ; rw [ ← Finset.sum_sub_distrib ] ; congr ; ext j ; split_ifs <;> ring <;> linarith;
  -- Bound the absolute value of the difference by the sum of the absolute values of the terms.
  have h_abs_diff : ∀ n : ℕ, n ≥ 1 → |pval f M n * pval g M n - pval (f * g) N n| ≤ ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j > N then |(f.coeff i : ℝ) * (g.coeff j : ℝ)| * (n : ℝ) ^ (-(N + 1)) else 0) := by
    intros n hn
    rw [h_diff n hn];
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _ |> le_trans <| Finset.sum_le_sum fun j hj => _ );
    split_ifs <;> norm_num [ abs_mul ];
    exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast ) ( by linarith ) ) ( by positivity );
  refine' ⟨ ∑ i ∈ Finset.Icc ( order f ) M, ∑ j ∈ Finset.Icc ( order g ) M, if i + j > N then |↑ ( f.coeff i ) * ↑ ( g.coeff j )| else 0, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ⟩;
  convert h_abs_diff n hn using 1 ; simp +decide [ Finset.sum_mul _ _ _ ]

/-! ## Governance: algebraic closure -/

theorem Governs.zero : Governs (0 : ℚ⸨X⸩) (fun _ => 0) := by
  -- By definition of Governs, we need to show that for every N, the difference between the sequence and the partial sum is O(n^{-(N+1)}).
  intro N
  use 0
  simp [pval]

theorem Governs.one : Governs (1 : ℚ⸨X⸩) (fun _ => 1) := by
  intro N
  by_cases hN : 0 ≤ N;
  · use 0; norm_num [ pval ];
    use 1; intro b hb; erw [ finsum_eq_sum_of_support_subset ] <;> norm_num;
    case s => exact { 0 };
    · aesop;
    · intro x hx; contrapose! hx; aesop;
  · refine' ⟨ 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ⟩;
    simp +decide [ pval ];
    rw [ finsum_eq_zero_of_forall_eq_zero ] <;> norm_num;
    · exact one_le_zpow₀ ( by norm_cast ) ( by linarith );
    · intro x; by_cases hx : x = 0 <;> simp +decide [ hx, hN ] ;

theorem Governs.polyBounded {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) : PolyBounded a := by
  have := @h 0;
  convert BigOpow.polyBounded this |> PolyBounded.add <| pval_polyBounded f 0 using 1 ; ext n ; ring

theorem Governs.add {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g b) : Governs (f + g) (fun n => a n + b n) := by
  -- Apply the additivity of BigOpow to combine the remainders.
  intros N
  apply BigOpow.add (hf N) (hg N) |> fun h => by
    convert h using 2 ; simp +decide [ pval_add ] ; ring

theorem Governs.neg {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : Governs f a) :
    Governs (-f) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N;
  use C;
  simp_all +decide [ pval_neg ];
  exact ⟨ hC.choose, fun n hn => by rw [ neg_add_eq_sub, abs_sub_comm ] ; exact hC.choose_spec n hn ⟩

theorem Governs.mul {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g b) : Governs (f * g) (fun n => a n * b n) := by
  intro N
  set M : ℤ :=
    (Int.natAbs N : ℤ) + (Int.natAbs f.order : ℤ) + (Int.natAbs g.order : ℤ) + 1 with hMdef
  have hM1 : N ≤ M := by omega
  have hM2 : N - f.order ≤ M := by omega
  have hM3 : N - g.order ≤ M := by omega
  have hmain := pval_mul_sub_bigOpow f g N M hM1 hM2 hM3
  have h1 : BigOpow (fun n => pval f M n * (b n - pval g M n)) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (pval_bigOpow f M) (hg M)) (by omega)
  have h2 : BigOpow (fun n => (a n - pval f M n) * pval g M n) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (hf M) (pval_bigOpow g M)) (by omega)
  have h3 : BigOpow (fun n => (a n - pval f M n) * (b n - pval g M n)) (-(N + 1)) :=
    BigOpow.mono (BigOpow.mul (hf M) (hg M)) (by omega)
  have key : (fun n => a n * b n - pval (f * g) N n)
      = fun n => ((pval f M n * pval g M n - pval (f * g) N n)
          + pval f M n * (b n - pval g M n)) + (a n - pval f M n) * pval g M n
          + (a n - pval f M n) * (b n - pval g M n) := by
    funext n; ring
  rw [key]
  exact BigOpow.add (BigOpow.add (BigOpow.add hmain h1) h2) h3

/-! ## Governance: uniqueness and compatibility with `∼` -/

/-
If `(aₙ)` is negligible relative to the truncated Poincaré sums of `f`, then
`f = 0`.
-/
theorem Governs.eq_zero_of_negligible {f : ℚ⸨X⸩} (h : Governs f (fun _ => 0)) :
    f = 0 := by
  contrapose! h;
  intro H
  obtain ⟨C, hC⟩ := H (f.order);
  -- By definition of $pval$, we have $pval f (order f) n = (f.coeff (order f) : ℝ) * (n : ℝ) ^ (-(order f))$.
  have hpval : ∀ n ≥ 1, pval f (order f) n = (f.coeff (order f) : ℝ) * (n : ℝ) ^ (-(order f)) := by
    intro n hn
    simp [pval];
    rw [ finsum_eq_single ];
    case a => exact order f;
    · norm_num;
    · intro x hx; by_cases hx' : x ≤ order f <;> simp_all +decide [ HahnSeries.coeff_eq_zero_of_lt_order ] ;
      · exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_le_of_ne hx' hx;
      · simp +decide [ hx', not_le_of_gt hx' ];
  -- Substitute $pval f (order f) n$ into the inequality.
  have h_subst : ∀ᶠ n : ℕ in atTop, |(f.coeff (order f) : ℝ)| * (n : ℝ) ^ (-(order f)) ≤ C * (n : ℝ) ^ (-(order f + 1)) := by
    filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_nonneg ];
  -- Divide both sides of the inequality by $n^{-(order f)}$.
  have h_div : ∀ᶠ n : ℕ in atTop, |(f.coeff (order f) : ℝ)| ≤ C * (n : ℝ) ^ (-1 : ℤ) := by
    filter_upwards [ h_subst, Filter.eventually_gt_atTop 0 ] with n hn hn' ; convert le_div_iff₀ ( by positivity ) |>.2 hn using 1 ; group;
    rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring;
  norm_num [ zpow_neg_one ] at *;
  obtain ⟨ a, ha ⟩ := h_div;
  exact absurd ( le_of_tendsto_of_tendsto tendsto_const_nhds ( tendsto_const_nhds.mul ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) ( Filter.eventually_atTop.mpr ⟨ a, ha ⟩ ) ) ( by norm_num [ show f.coeff ( order f ) ≠ 0 from by aesop ] )

/-
**Uniqueness of the governing series.**
-/
theorem Governs.unique {f g : ℚ⸨X⸩} {a : ℕ → ℝ}
    (hf : Governs f a) (hg : Governs g a) : f = g := by
  -- From hf : Governs f a and hg : Governs g a, form Governs.add hf (Governs.neg hg) : Governs (f + -g) (fun n => a n + - a n).
  have h_add_neg : Governs (f + -g) (fun n => a n + - a n) := by
    convert Governs.add hf ( Governs.neg hg ) using 1;
  -- Apply Governs.eq_zero_of_negligible to get f + -g = 0.
  have h_eq_zero : f + -g = 0 := by
    apply Governs.eq_zero_of_negligible;
    simpa using h_add_neg;
  simpa using eq_neg_of_add_eq_zero_left h_eq_zero

/-
A sequence equivalent to a governed one is governed by the same series.
-/
theorem Governs.congr {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : Governs f a) (hab : AsymEquiv a b) : Governs f b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval f N n) + (b n - a n)) (-(N + 1)) := by
    exact BigOpow.add ( hf N ) ( negligible_iff_bigOpow.mp ( AsymEquiv.symm hab ) _ ) |> fun ⟨ C, hC ⟩ => ⟨ C, hC ⟩
  generalize_proofs at *; (
  convert h_sum using 2 ; ring!;)

/-
Two sequences governed by the *same* series are asymptotically equivalent.
-/
theorem Governs.asymEquiv_of_eq {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : Governs f a) (hb : Governs f b) : AsymEquiv a b := by
  rw [ AsymEquiv, negligible_iff_bigOpow ];
  intro k; specialize ha ( k - 1 ) ; specialize hb ( k - 1 ) ; simp_all +decide [ sub_eq_add_neg ] ;
  obtain ⟨ C₁, hC₁ ⟩ := ha; obtain ⟨ C₂, hC₂ ⟩ := hb; use C₁ + C₂; filter_upwards [ hC₁, hC₂ ] with n hn₁ hn₂; rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp hn₁, abs_le.mp hn₂ ] ;

/-
Governance by `0` is exactly negligibility.
-/
theorem governs_zero_iff {a : ℕ → ℝ} : Governs (0 : ℚ⸨X⸩) a ↔ Negligible a := by
  constructor;
  · intro h;
    simp_all +decide [ Governs, BigOpow ];
    convert negligible_iff_bigOpow.mpr _;
    intro k; obtain ⟨ C, N, hC ⟩ := h ( k - 1 ) ; exact ⟨ C, Filter.eventually_atTop.mpr ⟨ N, fun n hn => by simpa [ neg_add_eq_sub ] using hC n hn ⟩ ⟩ ;
  · intro ha N;
    obtain ⟨ C, hC ⟩ := negligible_iff_bigOpow.mp ha ( N + 1 );
    exact ⟨ C, by simpa [ pval_zero ] using hC ⟩

/-! ## Realizability (surjectivity) -/

/-
Geometric-tail helper: a finite sum of `2^{-k}` over integers `k ≥ 1` is `≤ 2`.
-/
theorem zpow_two_neg_sum_le (S : Finset ℤ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, (2 : ℝ) ^ (-k) ≤ 2 := by
  -- Reindex the integer sum to naturals. Since every k ∈ S has k ≥ 1, the map k ↦ k.toNat is injective on S and (2:ℝ)^(-k) = (1/2)^(k.toNat).
  have h_reindex : ∑ k ∈ S, (2 : ℝ) ^ (-k : ℤ) = ∑ j ∈ Finset.image Int.toNat S, (1 / 2 : ℝ) ^ j := by
    rw [ Finset.sum_image ];
    · refine' Finset.sum_congr rfl fun x hx => _;
      rcases x with ( _ | _ | x ) <;> norm_num at *;
      · ring;
        norm_num;
      · exact absurd ( hS _ hx ) ( by decide );
      · linarith [ hS _ hx, Int.negSucc_lt_zero ( x + 1 ) ];
    · exact fun x hx y hy hxy => by linarith [ Int.toNat_of_nonneg ( by linarith [ hS x hx ] : 0 ≤ x ), Int.toNat_of_nonneg ( by linarith [ hS y hy ] : 0 ≤ y ) ] ;
  exact h_reindex ▸ le_trans ( Summable.sum_le_tsum ( Finset.image Int.toNat S ) ( fun _ _ => by positivity ) ( summable_geometric_two ) ) ( by rw [ tsum_geometric_two ] )

open Classical in
/-- **Borel-type diagonal truncation.**  Realizes a Laurent series `f` as a real sequence:
at step `n`, include the coefficient of exponent `k` only once `n` exceeds the threshold
`(|f_k| + 1)·2^{k⁺}`; this makes the tail geometrically small while keeping every fixed
level eventually complete. -/
noncomputable def borelSeq (f : ℚ⸨X⸩) (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter
      (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)),
    (f.coeff k : ℝ) * (n : ℝ) ^ (-k)

/-
The Borel truncation is governed by `f`.
-/
theorem governs_borelSeq (f : ℚ⸨X⸩) : Governs f (borelSeq f) := by
  intro N
  unfold borelSeq;
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) ∩ Finset.Icc f.order N = Finset.Icc f.order N := by
    have h_eventually_complete : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ∈ Finset.Icc f.order N, (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n := by
      have h_finite : Set.Finite (Set.image (fun k : ℤ => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat)) (Set.Icc (order f) N)) := by
        exact Set.Finite.image _ <| Set.finite_Icc _ _;
      obtain ⟨ M, hM ⟩ := h_finite.bddAbove; use ⌈M⌉₊ + 1; intros n hn k hk; exact le_trans ( hM <| Set.mem_image_of_mem _ <| Finset.mem_Icc.mp hk ) <| by linarith [ Nat.le_ceil M, show ( n : ℝ ) ≥ ⌈M⌉₊ + 1 by exact_mod_cast hn ] ;
    simp_all +decide [ Finset.ext_iff ];
    exact ⟨ h_eventually_complete.choose + Int.toNat N + 1, fun n hn k hk₁ hk₂ => ⟨ by linarith [ Int.self_le_toNat N ], h_eventually_complete.choose_spec n ( by linarith ) k hk₁ hk₂ ⟩ ⟩;
  -- For $n \geq n₀$, we can split the sum into two parts: one over $k \leq N$ and one over $k > N$.
  have h_split : ∀ n ≥ n₀, ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n), (f.coeff k : ℝ) * (n : ℝ) ^ (-k) - pval f N n = ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    intro n hn; rw [ show pval f N n = ∑ k ∈ Finset.Icc ( order f ) N, ( f.coeff k : ℝ ) * n ^ ( -k ) from ?_ ] ;
    · rw [ ← Finset.sum_sdiff <| hn₀ n hn ▸ Finset.inter_subset_left ] ; aesop;
    · exact pval_eq_finset_sum f N n;
  -- For $n \geq n₀$, we can bound the sum over $k > N$.
  have h_bound : ∀ n ≥ n₀ + 1, |∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)|) * (n : ℝ) ^ (-(N + 1)) + 2 * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    have h_bound : ∀ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, |(f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else 2 ^ (-k : ℤ)) * (n : ℝ) ^ (-(N + 1)) := by
      intro k hk
      by_cases hk_le : k ≤ max N 0 + 1;
      · simp_all +decide [ abs_mul, abs_of_nonneg ];
        gcongr;
        rw [ ← zpow_neg ];
        exact zpow_le_zpow_right₀ ( mod_cast by linarith ) ( by linarith [ hk.2 hk.1.1.1 ] );
      · have h_bound : |(f.coeff k : ℝ)| ≤ (n : ℝ) * 2 ^ (-k : ℤ) := by
          rcases k with ( _ | k ) <;> norm_num [ zpow_neg, zpow_ofNat ] at *;
          · rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> first | positivity | nlinarith [ pow_pos ( zero_lt_two' ℝ ) ‹_› ] ;
          · linarith [ Int.negSucc_lt_zero k, le_max_left N 0, le_max_right N 0 ];
        rw [ if_neg hk_le, abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ n ^ ( -k ) ) ];
        refine le_trans ( mul_le_mul_of_nonneg_right h_bound <| by positivity ) ?_;
        rw [ mul_assoc, mul_comm ];
        rw [ mul_assoc, ← zpow_add_one₀ ( by norm_cast; linarith ) ];
        exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast; linarith ) ( by linarith [ le_max_left N 0, le_max_right N 0 ] ) ) ( by positivity );
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum h_bound ) _ );
    have h_sum_bound : ∑ k ∈ Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N, (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else 2 ^ (-k : ℤ)) ≤ ∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)| + ∑ k ∈ Finset.filter (fun k => k > max N 0 + 1) (Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N), 2 ^ (-k : ℤ) := by
      rw [ Finset.sum_ite ];
      gcongr;
      · grind;
      · exact fun h => not_le.mp h;
    have h_sum_bound : ∑ k ∈ Finset.filter (fun k => k > max N 0 + 1) (Finset.filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ n) (Finset.Icc f.order n) \ Finset.Icc f.order N), (2 : ℝ) ^ (-k : ℤ) ≤ 2 := by
      apply zpow_two_neg_sum_le;
      grind;
    rw [ ← Finset.sum_mul _ _ _ ];
    rw [ ← add_mul ] ; gcongr ; linarith;
  use ( ∑ k ∈ Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ), |↑ ( f.coeff k )| ) + 2;
  filter_upwards [ Filter.eventually_ge_atTop ( n₀ + 1 ) ] with n hn using by rw [ h_split n ( by linarith ) ] ; exact le_trans ( h_bound n hn ) ( by rw [ add_mul ] ) ;

/-- **Realizability.**  Every Laurent series governs some real sequence. -/
theorem Governs.exists (f : ℚ⸨X⸩) : ∃ a : ℕ → ℝ, Governs f a :=
  ⟨borelSeq f, governs_borelSeq f⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.GoverningGeneral
   ###################################################################### -/
section
/-!
# The governing-family isomorphism, general (continuous) case (Theorems 4.4 / 1.3)

This file is the **fully general form** of the paper's main isomorphism theorem.  It
generalizes the constant-family case (`RequestProject.QPCF.GoverningIso`,
`S₁/∼ ≅ Q((t))`) and the residue-class case (`RequestProject.QPCF.GoverningFamily`,
`S^(M)/∼ ≅ (ZMod M → Q((t)))`) all the way to governance by an arbitrary **continuous**
family `F : Ẑ → Q((t))` over the profinite completion `Ẑ` (`RequestProject.QPCF.Profinite`).

A real sequence `(aₙ)` is *governed* by a continuous family `F ∈ C(Ẑ, Q((t)))` when, for
every truncation order `N`, `aₙ − ∑_{k ≤ N} F(n)_k n^{-k} = O(n^{-(N+1)})`, where `F(n)`
denotes `F` evaluated at the image of `n` in `Ẑ` (Definition 3.1 / Proposition 3.7).

Main results (all sorry-free, standard axioms only):

* `GovC F a` — Poincaré governance by a continuous family.
* Uniform bounds over the compact space `Ẑ` (`coeff_uniform_bound`, `order_uniform_bound`).
* Closure under the ring operations (`GovC.zero/one/add/mul/neg`).
* Uniqueness of the governing family (`GovC.unique`), via density of `ℕ` in `Ẑ` and
  continuity of coefficient extraction.
* Realizability / surjectivity (`GovC.exists`), via a Borel-type diagonal truncation with
  uniform tail control.
* Compatibility with `∼` (`GovC.congr`, `GovC.asymEquiv_of_eq`).
* `govGenSubring`, `govGenPhi : S →+* C(Ẑ, Q((t)))`, its surjectivity and kernel.
* **`governingGenIso : (S ⧸ ker Φ) ≃+* C(Ẑ, Q((t)))`** — the ring isomorphism
  `S/∼ ≅ C(Ẑ, Q((t)))`, the fully general form of Theorems 4.4 / 1.3.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries WithZero
open WithZero

/-- **Poincaré governance by a continuous family (Definition 3.1 / Proposition 3.7).**
`(aₙ)` is governed by `F ∈ C(Ẑ, Q((t)))` if for every order `N`,
`aₙ - ∑_{k ≤ N} F(n)_k n^{-k} = O(n^{-(N+1)})`, where `F(n) = F (ofNat n)`. -/
def GovC (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval (F (ZHat.ofNat n)) N n) (-(N + 1))

/-! ## Uniform bounds over the compact space `Ẑ` -/

/-- **Uniform coefficient bound.**  A continuous family has, at each fixed exponent `k`,
uniformly bounded `k`-th coefficient over the compact space `Ẑ`. -/
theorem coeff_uniform_bound (F : C(ZHat, ℚ⸨X⸩)) (k : ℤ) :
    ∃ B : ℝ, ∀ r : ZHat, |((F r).coeff k : ℝ)| ≤ B := by
  have hcont : Continuous (fun r : ZHat => |((F r).coeff k : ℝ)|) := by
    have h2 : Continuous (fun f : ℚ⸨X⸩ => f.coeff k) :=
      (LaurentSeries.uniformContinuous_coeff k).continuous
    fun_prop
  obtain ⟨r0, -, hr0⟩ :=
    (isCompact_univ (X := ZHat)).exists_isMaxOn ⟨ZHat.ofNat 0, trivial⟩ hcont.continuousOn
  exact ⟨_, fun r => hr0 (Set.mem_univ r)⟩

/-
**Uniform order bound.**  A continuous family has a uniform lower bound on the `t`-adic
order over the compact space `Ẑ`: there is `L` with `(F r)_k = 0` for all `r` and all
`k < L`.
-/
theorem order_uniform_bound (F : C(ZHat, ℚ⸨X⸩)) :
    ∃ L : ℤ, ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0 := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : ZHat, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : ZHat, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
      have h_empty : ⋂ m : ℕ, {r : ZHat | Valued.v (F r) > WithZero.exp (m : ℤ)} = ∅ := by
        ext r
        simp [Set.mem_iInter];
        by_cases h : Valued.v ( F r ) = 0;
        · exact ⟨ 0, h.symm ▸ by simp +decide ⟩;
        · cases' h' : Valued.v ( F r ) with m hm;
          · contradiction;
          · cases' m with m hm;
            use Int.toNat m + 1;
            cases m <;> simp_all +decide [ WithZero.exp ];
            exact le_trans ( Int.negSucc_lt_zero _ |> le_of_lt ) ( by norm_num )
      contrapose! h_empty;
      apply_rules [ IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed ];
      · refine' directed_of_isDirected_le _;
        intro i j hij; intro r hr; exact lt_of_le_of_lt ( WithZero.exp_le_exp.mpr ( mod_cast hij ) ) hr;
      · intro m;
        refine' IsClosed.isCompact _;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
      · intro m;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
    use m₀;
  use -m₀;
  intro r k hk;
  have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ( D := -m₀ ) ( f := F r );
  exact this.mp ( by simpa using hm₀ r ) k hk

/-
A finite-range uniform coefficient bound: a single `B` bounding all coefficients with
exponent in `[Lb, U]` uniformly over `Ẑ`.
-/
theorem coeff_uniform_bound_range (F : C(ZHat, ℚ⸨X⸩)) (Lb U : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ZHat, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B := by
  -- By the Uniform Coefficient Bound, each coefficient is bounded.
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℝ, ∀ r : ZHat, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B k := by
    exact ⟨ fun k => Classical.choose ( coeff_uniform_bound F k ), fun r k hk₁ hk₂ => Classical.choose_spec ( coeff_uniform_bound F k ) r ⟩;
  exact ⟨ ∑ k ∈ Finset.Icc Lb U, |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r k hk₁ hk₂ => le_trans ( hB r k hk₁ hk₂ ) ( le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun x _ => abs_nonneg ( B x ) ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ⟩

/-! ## Basic closure properties -/

theorem GovC.zero : GovC (0 : C(ZHat, ℚ⸨X⸩)) (fun _ => 0) := by
  intro N
  have : (fun n => (0 : ℝ) - pval ((0 : C(ZHat, ℚ⸨X⸩)) (ZHat.ofNat n)) N n)
      = fun n => (0 : ℝ) - pval (0 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.zero N

theorem GovC.one : GovC (1 : C(ZHat, ℚ⸨X⸩)) (fun _ => 1) := by
  intro N
  have : (fun n => (1 : ℝ) - pval ((1 : C(ZHat, ℚ⸨X⸩)) (ZHat.ofNat n)) N n)
      = fun n => (1 : ℝ) - pval (1 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.one N

theorem GovC.add {F G : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G b) : GovC (F + G) (fun n => a n + b n) := by
  intro N
  have key := BigOpow.add (hf N) (hg N)
  have hEq : (fun n => (a n + b n) - pval ((F + G) (ZHat.ofNat n)) N n)
      = fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - pval (G (ZHat.ofNat n)) N n) := by
    funext n
    rw [ContinuousMap.add_apply, pval_add]; ring
  rw [hEq]; exact key

theorem GovC.neg {F : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ} (hf : GovC F a) :
    GovC (-F) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEq : (-a n) - pval ((-F) (ZHat.ofNat n)) N n
      = -((a n) - pval (F (ZHat.ofNat n)) N n) := by
    rw [ContinuousMap.neg_apply, pval_neg]; ring
  rw [hEq, abs_neg]; exact hn

/-
**Pointwise Cauchy-product bound** (the pointwise content of `pval_mul_sub_bigOpow`,
with the constant exposed as an explicit double sum).
-/
theorem pval_mul_sub_pointwise (f g : ℚ⸨X⸩) (N M : ℤ)
    (hM2 : N - f.order ≤ M) (hM3 : N - g.order ≤ M) (n : ℕ) (hn : 1 ≤ n) :
    |pval f M n * pval g M n - pval (f * g) N n|
      ≤ (∑ i ∈ Finset.Icc f.order M, ∑ j ∈ Finset.Icc g.order M,
          (if i + j > N then |(f.coeff i : ℝ)| * |(g.coeff j : ℝ)| else 0)) * (n : ℝ) ^ (-(N + 1)) := by
  have h_abs_diff : |pval f M n * pval g M n - pval (f * g) N n| ≤ ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, |(f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) * (if i + j > N then 1 else 0)| := by
    have h_expand : pval f M n * pval g M n - pval (f * g) N n = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) * (if i + j > N then 1 else 0) := by
      rw [ pval_eq_finset_sum, pval_eq_finset_sum, pval_eq_finset_sum ];
      have h_prod : ∑ k ∈ Finset.Icc (order (f * g)) N, (f * g).coeff k * (n : ℝ) ^ (-k) = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, (if i + j ≤ N then (f.coeff i : ℝ) * (g.coeff j : ℝ) * (n : ℝ) ^ (-(i + j)) else 0) := by
        have h_cauchy_prod : ∀ k : ℤ, k ≤ N → (f * g).coeff k = ∑ i ∈ Finset.Icc (order f) M, ∑ j ∈ Finset.Icc (order g) M, if i + j = k then (f.coeff i) * (g.coeff j) else 0 := by
          intro k hk;
          rw [ ← Finset.sum_product' ];
          rw [ ← Finset.sum_filter ];
          refine' Finset.sum_subset _ _ <;> intro x hx <;> simp_all +decide [ Finset.mem_addAntidiagonal ];
          · exact ⟨ ⟨ HahnSeries.order_le_of_coeff_ne_zero hx.1, by linarith [ HahnSeries.order_le_of_coeff_ne_zero hx.2.1 ] ⟩, ⟨ HahnSeries.order_le_of_coeff_ne_zero hx.2.1, by linarith [ HahnSeries.order_le_of_coeff_ne_zero hx.1 ] ⟩ ⟩;
          · tauto;
        rw [ Finset.sum_congr rfl fun k hk => by rw [ h_cauchy_prod k ( Finset.mem_Icc.mp hk |>.2 ) ] ];
        simp +decide [ Finset.sum_mul _ _ _, Finset.mul_sum ];
        rw [ Finset.sum_comm, Finset.sum_congr rfl ];
        intro i hi; rw [ Finset.sum_comm ] ; refine' Finset.sum_congr rfl fun j hj => _ ; split_ifs <;> simp_all +decide [ zpow_add₀, zpow_neg ] ;
        · rw [ Finset.sum_eq_single ( i + j ) ] <;> norm_num;
          · exact Or.inl ( by rw [ ← zpow_neg ] ; ring );
          · grind;
          · contrapose!;
            exact fun _ => ⟨ by exact le_trans ( HahnSeries.order_mul ( by aesop ) ( by aesop ) |> le_of_eq ) ( add_le_add ( HahnSeries.order_le_of_coeff_ne_zero ( by aesop ) ) ( HahnSeries.order_le_of_coeff_ne_zero ( by aesop ) ) ), by linarith ⟩;
        · exact Finset.sum_eq_zero fun x hx => by rw [ if_neg ( by linarith [ Finset.mem_Icc.mp hx ] ) ] ; ring;
      rw [ h_prod, Finset.sum_mul ];
      simp +decide [ Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm, zpow_add₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ];
      rw [ ← Finset.sum_sub_distrib ] ; congr ; ext i ; rw [ ← Finset.sum_sub_distrib ] ; congr ; ext j ; split_ifs <;> linarith;
    exact h_expand.symm ▸ le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _ );
  refine le_trans h_abs_diff ?_;
  rw [ Finset.sum_mul _ _ _ ];
  refine' Finset.sum_le_sum fun i hi => _;
  rw [ Finset.sum_mul _ _ _ ] ; refine' Finset.sum_le_sum fun j hj => _ ; split_ifs <;> simp_all +decide [ abs_mul ];
  exact mul_le_mul_of_nonneg_left ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith ) ) ( by positivity )

/-
**The uniform Cauchy-product estimate.**  The heart of `GovC.mul`.  With a common
uniform order lower bound `L` and `M` large enough (`N ≤ M`, `N - L ≤ M`), the product of
the truncated Poincaré sums (to order `M`) agrees with the truncated product (to order `N`)
up to `O(n^{-(N+1)})`, with a constant uniform over `Ẑ`.
-/
theorem pval_mul_sub_bigOpow_uniform (F G : C(ZHat, ℚ⸨X⸩)) (N M L : ℤ)
    (hLF : ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0)
    (hLG : ∀ r : ZHat, ∀ k : ℤ, k < L → (G r).coeff k = 0)
    (hM2 : N - L ≤ M) :
    BigOpow (fun n => pval (F (ZHat.ofNat n)) M n * pval (G (ZHat.ofNat n)) M n
        - pval (F (ZHat.ofNat n) * G (ZHat.ofNat n)) N n) (-(N + 1)) := by
  -- Set the uniform constant `C` using the bounds from `coeff_uniform_bound_range`.
  obtain ⟨B, hB0, hB⟩ := coeff_uniform_bound_range F L M
  obtain ⟨B', hB0', hB'⟩ := coeff_uniform_bound_range G L M
  set C := ((Finset.Icc L M).card * (Finset.Icc L M).card : ℝ) * (B * B') with hC_def;
  -- We prove `∀ n ≥ 1, |pval (f n) M n * pval (g n) M n - pval (f n * g n) N n| ≤ C * (n:ℝ)^(-(N+1))`, then finish with `⟨C, by filter_upwards [Filter.eventually_ge_atTop 1] with n hn using ...⟩`.
  have h_bound : ∀ n ≥ 1, |pval (F (ZHat.ofNat n)) M n * pval (G (ZHat.ofNat n)) M n - pval (F (ZHat.ofNat n) * G (ZHat.ofNat n)) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    by_cases hfn : F (ZHat.ofNat n) = 0 ∨ G (ZHat.ofNat n) = 0;
    · cases hfn <;> simp +decide [ * ]; all_goals positivity;
    · have h_order : (F (ZHat.ofNat n)).order ≥ L ∧ (G (ZHat.ofNat n)).order ≥ L := by
        constructor <;> contrapose! hfn;
        · exact Or.inl <| by_contra fun h => absurd ( hLF ( ZHat.ofNat n ) _ hfn ) ( by simpa using HahnSeries.coeff_order_ne_zero h );
        · exact Or.inr <| by_contra fun h => by have := hLG ( ZHat.ofNat n ) ( order ( G ( ZHat.ofNat n ) ) ) hfn; exact absurd this ( by simp +decide [ h, coeff_order_eq_zero ] ) ;
      have h_bound : ∀ i ∈ Finset.Icc (order (F (ZHat.ofNat n))) M, ∀ j ∈ Finset.Icc (order (G (ZHat.ofNat n))) M, |((F (ZHat.ofNat n)).coeff i : ℝ)| * |((G (ZHat.ofNat n)).coeff j : ℝ)| ≤ B * B' := by
        exact fun i hi j hj => mul_le_mul ( hB _ _ ( by linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith [ Finset.mem_Icc.mp hi ] ) ) ( hB' _ _ ( by linarith [ Finset.mem_Icc.mp hj ] ) ( by linarith [ Finset.mem_Icc.mp hj ] ) ) ( by positivity ) ( by positivity );
      have h_sum_bound : ∑ i ∈ Finset.Icc (order (F (ZHat.ofNat n))) M, ∑ j ∈ Finset.Icc (order (G (ZHat.ofNat n))) M, (if i + j > N then |((F (ZHat.ofNat n)).coeff i : ℝ)| * |((G (ZHat.ofNat n)).coeff j : ℝ)| else 0) ≤ (Finset.Icc L M).card * (Finset.Icc L M).card * (B * B') := by
        refine' le_trans ( Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => _ ) _;
        use fun i j => B * B';
        · split_ifs <;> [ exact h_bound i hi j hj; exact mul_nonneg hB0 hB0' ];
        · simp +decide [ mul_assoc, mul_comm, mul_left_comm ];
          gcongr <;> omega;
      convert le_trans ( pval_mul_sub_pointwise ( F ( ZHat.ofNat n ) ) ( G ( ZHat.ofNat n ) ) N M ?_ ?_ n hn ) ( mul_le_mul_of_nonneg_right h_sum_bound <| by positivity ) using 1; all_goals linarith;
  exact ⟨ C, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => h_bound n hn ⟩ ⟩

/-
**A uniform `O`-bound for the truncated Poincaré sums of a continuous family.**
-/
theorem pval_bigOpow_uniform (F : C(ZHat, ℚ⸨X⸩)) (M L : ℤ)
    (hL : ∀ r : ZHat, ∀ k : ℤ, k < L → (F r).coeff k = 0) :
    BigOpow (fun n => pval (F (ZHat.ofNat n)) M n) (-L) := by
  have h_pval_finite : ∀ n : ℕ, |pval (F (ZHat.ofNat n)) M n| ≤ (∑ k ∈ Finset.Icc L M, |((F (ZHat.ofNat n)).coeff k : ℝ)| * (n : ℝ) ^ (-k)) := by
    intro n; rw [ pval_eq_finset_sum ] ; simp +decide ;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
    rotate_left;
    exact Finset.Icc ( order ( F ( ZHat.ofNat n ) ) ) M |> Finset.filter fun k => k ≥ L;
    · exact fun x hx => Finset.mem_Icc.mpr ⟨ Finset.mem_filter.mp hx |>.2, Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) |>.2 ⟩;
    · exact fun _ _ _ => by positivity;
    · rw [ Finset.sum_filter ];
      gcongr with k hk;
      by_cases hk' : k ≥ L <;> simp [ hk' ];
      rw [ hL ( ZHat.ofNat n ) k (by omega) ]; simp
  obtain ⟨ B, hB₀, hB ⟩ := coeff_uniform_bound_range F L M;
  have h_sum_bound : ∀ n : ℕ, n ≥ 1 → |pval (F (ZHat.ofNat n)) M n| ≤ (∑ k ∈ Finset.Icc L M, B * (n : ℝ) ^ (-L)) := by
    exact fun n hn => le_trans ( h_pval_finite n ) ( Finset.sum_le_sum fun k hk => mul_le_mul ( hB _ _ ( Finset.mem_Icc.mp hk |>.1 ) ( Finset.mem_Icc.mp hk |>.2 ) ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk |>.1, Finset.mem_Icc.mp hk |>.2 ] ) ) ( by positivity ) ( by positivity ) );
  refine ⟨ ∑ k ∈ Finset.Icc L M, B, ?_ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using le_trans ( h_sum_bound n hn ) ( by rw [ Finset.sum_mul _ _ _ ] )

theorem GovC.mul {F G : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G b) : GovC (F * G) (fun n => a n * b n) := by
  obtain ⟨ LF, hLF ⟩ := order_uniform_bound F
  obtain ⟨ LG, hLG ⟩ := order_uniform_bound G
  set L := min LF LG with hL_def;
  intro N
  set M := max N (max (N - L) 1) with hM_def;
  convert BigOpow.add ( BigOpow.add ( BigOpow.add ( pval_mul_sub_bigOpow_uniform F G N M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ( by omega ) ) ( BigOpow.mul ( pval_bigOpow_uniform F M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( pval_bigOpow_uniform G M L ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) using 1;
  ext; ring!;

/-! ## Uniqueness -/

/-- On `Q((t))`, the fibre `{g | g.coeff k = c}` of coefficient extraction is a
neighbourhood of any point `f₀` with `f₀.coeff k = c` (coefficient extraction is locally
constant in the `t`-adic topology). -/
theorem coeff_fiber_nhds (k : ℤ) (f₀ : ℚ⸨X⸩) :
    {g : ℚ⸨X⸩ | g.coeff k = f₀.coeff k} ∈ 𝓝 f₀ := by
  have hsub : {g : ℚ⸨X⸩ | Valued.v (g - f₀) ≤ exp (-(k + 1))} ⊆ {g : ℚ⸨X⸩ | g.coeff k = f₀.coeff k} := by
    intro g hg
    exact LaurentSeries.eq_coeff_of_valuation_sub_lt ℚ hg (by omega)
  refine Filter.mem_of_superset ?_ hsub
  have hcont : Continuous (fun g : ℚ⸨X⸩ => g - f₀) := by fun_prop
  have hball : IsOpen {x : ℚ⸨X⸩ | Valued.v x ≤ exp (-(k + 1))} :=
    Valued.isOpen_closedBall ℚ⸨X⸩ (exp_ne_zero (a := -(k + 1)))
  exact (hball.preimage hcont).mem_nhds (by simp)

/-- Pullback of `coeff_fiber_nhds` along a continuous family `H : Ẑ → Q((t))`. -/
theorem coeff_fiber_mem_nhds (H : C(ZHat, ℚ⸨X⸩)) (k : ℤ) (r₀ : ZHat) :
    {r : ZHat | (H r).coeff k = (H r₀).coeff k} ∈ 𝓝 r₀ :=
  H.continuous.continuousAt (coeff_fiber_nhds k (H r₀))

/-- The closed valuation ball pulls back to a neighbourhood on `Ẑ`. -/
theorem vball_mem_nhds (H : C(ZHat, ℚ⸨X⸩)) (r₀ : ZHat) (γ : ℤᵐ⁰) (hγ : γ ≠ 0)
    (hle : Valued.v (H r₀) ≤ γ) : {r : ZHat | Valued.v (H r) ≤ γ} ∈ 𝓝 r₀ :=
  ((Valued.isOpen_closedBall ℚ⸨X⸩ hγ).preimage H.continuous).mem_nhds hle

/-
If a continuous family `H` has the property that its truncated Poincaré sums along `ℕ`
are `O(n^{-(N+1)})` at every order `N`, then `H = 0`.  This is the analytic core of
uniqueness: it combines density of `ℕ` in `Ẑ`, the neighbourhood basis of `Ẑ`, and the
local constancy of coefficient extraction on `Q((t))`.
-/
theorem eq_zero_of_govNull (H : C(ZHat, ℚ⸨X⸩))
    (hN : ∀ N : ℤ, BigOpow (fun n => pval (H (ZHat.ofNat n)) N n) (-(N + 1))) : H = 0 := by
  -- By contradiction. Assume `H ≠ 0`. Then there is `r₀ : ZHat` with `H r₀ ≠ 0` (otherwise `H` is pointwise `0`, hence `H = 0` by `ContinuousMap.ext`).
  by_contra h_nonzero
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ZHat, H r₀ ≠ 0 := by
    exact not_forall.mp fun h => h_nonzero <| ContinuousMap.ext h;
  obtain ⟨k₀, c, hc⟩ : ∃ k₀ : ℤ, ∃ c : ℚ, c ≠ 0 ∧ (H r₀).coeff k₀ = c ∧ ∀ j < k₀, (H r₀).coeff j = 0 := by
    use (H r₀).order;
    exact ⟨ _, HahnSeries.coeff_order_ne_zero hr₀, rfl, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj ⟩;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $(H (ZHat.ofNat n)).coeff k₀ = c$ and $\forall j < k₀, (H (ZHat.ofNat n)).coeff j = 0$.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, {y : ZHat | ZHat.proj M y = ZHat.proj M r₀} ⊆ {r : ZHat | (H r).coeff k₀ = c ∧ ∀ j < k₀, (H r).coeff j = 0} := by
    have hV : {r : ZHat | (H r).coeff k₀ = c} ∩ {r : ZHat | Valued.v (H r) ≤ WithZero.exp (-k₀)} ∈ 𝓝 r₀ := by
      refine' Filter.inter_mem _ _;
      · convert coeff_fiber_mem_nhds H k₀ r₀ using 1 ; aesop;
      · apply vball_mem_nhds;
        · exact WithZero.exp_ne_zero;
        · rw [ LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ];
          exact hc.2.2;
    have := ZHat.exists_proj_subset r₀ hV;
    obtain ⟨ M, hM ⟩ := this; use M; intro y hy; specialize hM hy; simp_all +decide [ Set.subset_def ] ;
    have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ( f := H y ) ( D := k₀ ) ; aesop;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $pval (H (ZHat.ofNat n)) k₀ n = c * (n:ℝ)^(-k₀)$.
  have h_pval : ∀ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ → pval (H (ZHat.ofNat n)) k₀ n = c * (n:ℝ)^(-k₀) := by
    filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn hn' ; specialize hM hn' ; simp_all +decide [ pval_eq_finset_sum ] ;
    rw [ Finset.sum_eq_single k₀ ] <;> simp_all +decide [ Finset.sum_ite ];
    · exact fun j hj₁ hj₂ hj₃ => Or.inl <| hM.2 j <| lt_of_le_of_ne hj₂ hj₃;
    · exact fun h => False.elim <| h.not_ge <| HahnSeries.order_le_of_coeff_ne_zero <| by aesop;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ)^(-k₀) ≤ C * (n:ℝ)^(-(k₀+1))$.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, |pval (H (ZHat.ofNat n)) k₀ n| ≤ C * (n:ℝ)^(-(k₀+1)) := by
    obtain ⟨ C, hC ⟩ := hN k₀;
    use C;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ) ≤ C$.
  have h_bound : ∀ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ → |(c : ℝ)| * (n:ℝ) ≤ C := by
    filter_upwards [ h_pval, hC, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
    intro hnM
    have h_bound : |(c : ℝ)| * (n:ℝ)^(-k₀) ≤ C * (n:ℝ)^(-(k₀+1)) := by
      convert hn' using 1 ; rw [ hn hnM ] ; norm_num [ abs_mul, abs_of_nonneg, hn''.le ];
    convert mul_le_mul_of_nonneg_right h_bound ( show ( 0 : ℝ ) ≤ n ^ ( k₀ + 1 ) by positivity ) using 1 <;> ring;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; norm_num;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring_nf ; norm_num;
  -- By definition of $V$, we know that for all $n$ in some neighborhood of $r₀$, $|c| * (n:ℝ) ≤ C$ leads to a contradiction.
  have h_contradiction : ∃ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ ∧ |(c : ℝ)| * (n:ℝ) > C := by
    have h_contradiction : ∃ᶠ n in atTop, ZHat.proj M (ZHat.ofNat n) = ZHat.proj M r₀ := by
      convert ZHat.frequently_ofNat_proj r₀ M using 1;
    rw [ Filter.frequently_atTop ] at *;
    exact fun n => by rcases h_contradiction ( n + ⌈C / |(c : ℝ)|⌉₊ + 1 ) with ⟨ m, hm₁, hm₂ ⟩ ; exact ⟨ m, by linarith, hm₂, by nlinarith [ Nat.le_ceil ( C / |(c : ℝ)| ), show ( m : ℝ ) ≥ n + ⌈C / |(c : ℝ)|⌉₊ + 1 by exact_mod_cast hm₁, abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ), mul_div_cancel₀ C ( ne_of_gt ( abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ) ) ) ] ⟩ ;
  exact h_contradiction <| by filter_upwards [ h_bound ] with n hn hn' using by linarith [ hn hn'.1 ] ;

/-- **Uniqueness of the governing family.**  Two continuous families that govern the same
sequence are equal.  This uses density of `ℕ` in `Ẑ` and the continuity of coefficient
extraction. -/
theorem GovC.unique {F G : C(ZHat, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hf : GovC F a) (hg : GovC G a) : F = G := by
  have hH : ∀ N : ℤ, BigOpow (fun n => pval ((F - G) (ZHat.ofNat n)) N n) (-(N + 1)) := by
    intro N
    obtain ⟨C₁, hC₁⟩ := hf N
    obtain ⟨C₂, hC₂⟩ := hg N
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with n hn₁ hn₂
    have hpv : pval ((F - G) (ZHat.ofNat n)) N n
        = pval (F (ZHat.ofNat n)) N n - pval (G (ZHat.ofNat n)) N n := by
      rw [ContinuousMap.sub_apply,
        show F (ZHat.ofNat n) - G (ZHat.ofNat n) = F (ZHat.ofNat n) + (- G (ZHat.ofNat n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv]
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]
  have hz : F - G = 0 := eq_zero_of_govNull (F - G) hH
  rw [← sub_eq_zero]; exact hz

/-! ## Realizability -/

/-
**Pointwise Borel bound** (the pointwise content of `governs_borelSeq`, with the
completeness threshold taken as a hypothesis and the constant exposed).
-/
theorem borelSeq_sub_pval_le (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hcomplete : ∀ k : ℤ, f.order ≤ k → k ≤ N → (|(f.coeff k : ℝ)| + 1) * 2 ^ k.toNat ≤ (n : ℝ)) :
    |borelSeq f n - pval f N n|
      ≤ ((∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)|) + 2) * (n : ℝ) ^ (-(N + 1)) := by
  -- By definition of `borelSeq` and `pval`, we can split the difference into two sums.
  have h_split : borelSeq f n - pval f N n = ∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k) := by
    rw [ borelSeq, pval_eq_finset_sum f N n ];
    rw [ ← Finset.sum_sdiff ( show Finset.Icc ( f.order ) N ⊆ Finset.filter ( fun k => ( |( f.coeff k : ℝ )| + 1 ) * 2 ^ k.toNat ≤ n ) ( Finset.Icc ( f.order ) n ) from fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ by linarith [ Finset.mem_Icc.mp hx ], by linarith [ Finset.mem_Icc.mp hx, show ( n : ℤ ) ≥ N by
                                                                                                                                                                                                                                                                                                              contrapose! hcomplete;
                                                                                                                                                                                                                                                                                                              use N;
                                                                                                                                                                                                                                                                                                              refine' ⟨ _, le_rfl, _ ⟩;
                                                                                                                                                                                                                                                                                                              · linarith [ Finset.mem_Icc.mp hx ];
                                                                                                                                                                                                                                                                                                              · refine' lt_of_lt_of_le _ ( le_mul_of_one_le_left ( by positivity ) _ );
                                                                                                                                                                                                                                                                                                                · norm_cast at *;
                                                                                                                                                                                                                                                                                                                  exact lt_of_lt_of_le ( show n < 2 ^ n from Nat.recOn n ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ Nat.one_le_pow n 2 zero_lt_two ] ) ( pow_le_pow_right₀ ( by norm_num ) ( by linarith [ Int.self_le_toNat N ] ) );
                                                                                                                                                                                                                                                                                                                · exact le_add_of_nonneg_left ( abs_nonneg _ ) ] ⟩, hcomplete x ( by linarith [ Finset.mem_Icc.mp hx ] ) ( by linarith [ Finset.mem_Icc.mp hx ] ) ⟩ ) ] ; aesop;
  -- Bound the absolute value of the remaining sum.
  have h_bound : |∑ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, (f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (∑ k ∈ Finset.Icc (N + 1) (max N 0 + 1), |(f.coeff k : ℝ)| + ∑ k ∈ Finset.Ioc (max N 0 + 1) n, (2 : ℝ) ^ (-k)) * (n : ℝ) ^ (-(N + 1)) := by
    have h_bound : ∀ k ∈ (Finset.Icc f.order (n : ℤ)).filter (fun k => (|(f.coeff k : ℝ)| + 1) * 2 ^ (k.toNat) ≤ (n : ℝ)) \ Finset.Icc f.order N, |(f.coeff k : ℝ) * (n : ℝ) ^ (-k)| ≤ (if k ≤ max N 0 + 1 then |(f.coeff k : ℝ)| else (2 : ℝ) ^ (-k)) * (n : ℝ) ^ (-(N + 1)) := by
      intro k hk; split_ifs <;> simp_all +decide [ abs_mul, abs_of_nonneg, zpow_nonneg ] ;
      · gcongr;
        rw [ ← zpow_neg ] ; exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ hk.2 ( by linarith ) ] ) ;
      · -- Since $k > \max N 0 + 1$, we have $k \geq 1$.
        have hk_pos : 1 ≤ k := by
          linarith [ le_max_right N 0 ];
        -- Since $k > \max N 0 + 1$, we have $|(f.coeff k : ℝ)| \leq n * 2^{-k}$.
        have h_coeff_bound : |(f.coeff k : ℝ)| ≤ (n : ℝ) * (2 : ℝ) ^ (-k) := by
          rcases k with ( _ | k ) <;> norm_num [ zpow_neg, zpow_ofNat ] at *;
          · rw [ ← div_eq_mul_inv, le_div_iff₀ ] <;> first | positivity | nlinarith [ pow_pos ( zero_lt_two' ℝ ) ‹_› ] ;
          · tauto;
        refine le_trans ( mul_le_mul_of_nonneg_right h_coeff_bound <| by positivity ) ?_;
        group;
        rw [ mul_assoc, mul_comm ];
        rw [ mul_assoc, ← zpow_add_one₀ ( by positivity ) ] ; ring_nf;
        exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( by norm_cast ) ( by omega ) ) ( by positivity );
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum h_bound ) _ );
    rw [ ← Finset.sum_mul _ _ _ ];
    rw [ Finset.sum_ite ];
    gcongr; all_goals grind;
  refine h_split ▸ h_bound.trans ?_;
  gcongr;
  convert zpow_two_neg_sum_le _ _ using 1;
  exact fun k hk => by linarith [ Finset.mem_Ioc.mp hk, le_max_right N 0 ] ;

/-
**Uniform Borel diagonal bound.**  The Borel diagonal `n ↦ borelSeq (F (ofNat n)) n`
approximates the truncated Poincaré sums to order `N` with a uniform `O(n^{-(N+1)})`
error.
-/
theorem borel_diag_bigOpow (F : C(ZHat, ℚ⸨X⸩)) (N : ℤ) :
    BigOpow (fun n => borelSeq (F (ZHat.ofNat n)) n - pval (F (ZHat.ofNat n)) N n) (-(N + 1)) := by
  by_contra h;
  exact h <| by
    let ⟨L, hL⟩ := QPCF.order_uniform_bound F
    let ⟨B, hB0, hB⟩ := QPCF.coeff_uniform_bound_range F L (max N 0 + 1)
    have hBall : ∀ n : ℕ, ∀ k : ℤ, k ≤ max N 0 + 1 → |((F (ZHat.ofNat n)).coeff k : ℝ)| ≤ B := by
      exact fun n k hk => if hk' : k < L then by simp +decide [ hL _ _ hk' ] ; linarith else hB _ _ ( le_of_not_gt hk' ) hk
    refine' ⟨ ( Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ) ).card * B + 2, Filter.eventually_atTop.mpr ⟨ ⌈ ( B + 1 ) * 2 ^ ( Max.max N 0 |> Int.toNat ) ⌉₊ + 1, fun n hn => _ ⟩ ⟩;
    refine' le_trans ( borelSeq_sub_pval_le ( F ( ZHat.ofNat n ) ) N n ( by linarith ) _ ) _;
    · intro k hk₁ hk₂; refine' le_trans _ ( Nat.le_of_ceil_le ( by linarith : ⌈ ( B + 1 ) * 2 ^ ( max N 0 |> Int.toNat ) ⌉₊ ≤ n ) ) ;
      gcongr;
      · exact hBall n k ( by linarith [ le_max_left N 0, le_max_right N 0 ] );
      · norm_num;
      · grind;
    · gcongr;
      exact le_trans ( Finset.sum_le_sum fun x hx => hBall n x <| Finset.mem_Icc.mp hx |>.2 ) <| by norm_num;

/-- **Realizability (Lemma 6.5).**  Every continuous family governs some real sequence,
namely the Borel diagonal `n ↦ borelSeq (F (ofNat n)) n`. -/
theorem GovC.exists (F : C(ZHat, ℚ⸨X⸩)) : ∃ a : ℕ → ℝ, GovC F a :=
  ⟨fun n => borelSeq (F (ZHat.ofNat n)) n, fun N => borel_diag_bigOpow F N⟩

/-! ## Compatibility with `∼` -/

theorem GovC.congr {F : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC F a) (hab : AsymEquiv a b) : GovC F b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - a n)) (-(N + 1)) :=
    BigOpow.add (ha N) (negligible_iff_bigOpow.mp (AsymEquiv.symm hab) _)
  have : (fun n => b n - pval (F (ZHat.ofNat n)) N n)
      = fun n => (a n - pval (F (ZHat.ofNat n)) N n) + (b n - a n) := by
    funext n; ring
  rw [this]; exact h_sum

theorem GovC.asymEquiv_of_eq {F : C(ZHat, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC F a) (hb : GovC F b) : AsymEquiv a b := by
  rw [AsymEquiv, negligible_iff_bigOpow]
  intro k
  obtain ⟨C₁, hC₁⟩ := ha (k - 1)
  obtain ⟨C₂, hC₂⟩ := hb (k - 1)
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with n hn₁ hn₂
  have hk : (-(k - 1 + 1) : ℤ) = -k := by ring
  rw [hk] at hn₁ hn₂
  rw [abs_le] at hn₁ hn₂
  rw [abs_le, add_mul]
  constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]

/-! ## The isomorphism -/

/-- **The general sequence space `S`.**  Real sequences governed by *some* continuous
family over `Ẑ` form a subring of `(ℕ → ℝ)`. -/
noncomputable def govGenSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ F : C(ZHat, ℚ⸨X⸩), GovC F a}
  zero_mem' := ⟨0, GovC.zero⟩
  one_mem' := ⟨1, GovC.one⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovC.add hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovC.mul hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovC.neg hF⟩

/-- The continuous family governing a member of `S` (chosen; unique by `GovC.unique`). -/
noncomputable def govGenFamily (x : govGenSubring) : C(ZHat, ℚ⸨X⸩) :=
  Classical.choose x.2

theorem govGenFamily_spec (x : govGenSubring) : GovC (govGenFamily x) x.1 :=
  Classical.choose_spec x.2

theorem govGenFamily_eq_iff {x : govGenSubring} {F : C(ZHat, ℚ⸨X⸩)} :
    govGenFamily x = F ↔ GovC F x.1 := by
  constructor
  · rintro rfl; exact govGenFamily_spec x
  · intro h; exact GovC.unique (govGenFamily_spec x) h

/-- **The governing-family map `Φ` (Definition 3.8, general case).** -/
noncomputable def govGenPhi : govGenSubring →+* C(ZHat, ℚ⸨X⸩) where
  toFun := govGenFamily
  map_one' := govGenFamily_eq_iff.mpr GovC.one
  map_zero' := govGenFamily_eq_iff.mpr GovC.zero
  map_add' x y :=
    govGenFamily_eq_iff.mpr (GovC.add (govGenFamily_spec x) (govGenFamily_spec y))
  map_mul' x y :=
    govGenFamily_eq_iff.mpr (GovC.mul (govGenFamily_spec x) (govGenFamily_spec y))

@[simp] theorem govGenPhi_apply (x : govGenSubring) : govGenPhi x = govGenFamily x := rfl

/-- **Realizability / surjectivity (Lemma 6.5).** -/
theorem govGenPhi_surjective : Function.Surjective govGenPhi := by
  intro F
  obtain ⟨a, ha⟩ := GovC.exists F
  exact ⟨⟨a, ⟨F, ha⟩⟩, govGenFamily_eq_iff.mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govGenPhi_eq_iff_asymEquiv (x y : govGenSubring) :
    govGenPhi x = govGenPhi y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govGenPhi_apply] at h
    have hx := govGenFamily_spec x
    have hy := govGenFamily_spec y
    rw [h] at hx
    exact GovC.asymEquiv_of_eq hx hy
  · intro h
    simp only [govGenPhi_apply]
    have hx := govGenFamily_spec x
    have hxy : GovC (govGenFamily x) y.1 := GovC.congr hx h
    exact GovC.unique hxy (govGenFamily_spec y)

/-- **The general governing isomorphism (fully general form of Theorems 4.4 / 1.3).**
The ring `S/∼` is isomorphic to `C(Ẑ, Q((t)))`. -/
noncomputable def governingGenIso :
    (govGenSubring ⧸ RingHom.ker govGenPhi) ≃+* C(ZHat, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective govGenPhi_surjective

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section6
   ###################################################################### -/
section
/-!
# Section 6 — Proof of the isomorphism theorem

This file closes the remaining numbered statements of the paper's Section 6 ("Proof of
the isomorphism theorem"): **Lemma 6.3** (Sufficient precision), **Theorem 6.4** (Closure
and realization) and **Lemma 6.5** (Gluing), together with the assembled **Theorem 4.4**.

The homomorphism content of Section 6 (Proposition 6.1) and the algebraic content of
Lemma 6.2 (`order_mul_eq`, `isRat_of_mul_left/right`) are already established elsewhere in
the development (`RequestProject.QPCF.Governing`, `RequestProject.QPCF.LaurentRational`).

## What is proved here

* `lemma_6_3` — **Lemma 6.3 (Sufficient precision).**  Over a compact parameter space `X`
  (the paper's `Ẑ`), for two irrational families `Fa`, `Fb` whose formal partial-quotient
  degree functions `e_j`, `f_j` (and those of the sum `Fa + Fb`, the `d⁺_j`) are locally
  constant, the precision inequality (paper's (1))
  `2·∑_{j<J} d⁺_j + d⁺_J < 2·min(∑_{j<K} e_j, ∑_{j<K} f_j)`
  holds for a single depth `K = K(J)` uniform over `X`.  This is exactly the paper's
  argument: the left side is a locally constant (hence bounded) function of `x` for fixed
  `J`, and `corollary_5_4` (uniform degree growth, Section 5) makes the right side exceed
  that bound uniformly.

* `theorem_6_4_add` / `theorem_6_4_mul` — **Theorem 6.4 (Closure and realization).**  For
  `a, b` in the sequence space `S = govGenSubring`, there is a realized sequence `c ∈ S`
  with governing family `Φ(c) = Φ(a) + Φ(b)` (resp. `Φ(a)·Φ(b)`) and `a + b ∼ c` (resp.
  `a·b ∼ c`).  `c` is the Borel diagonal realization of the sum/product family
  (`GovC.exists`, the constructive content of Lemma 6.5); `a + b ∼ c` because both are
  governed by the same family (`GovC.asymEquiv_of_eq`).

* `lemma_6_5` — **Lemma 6.5 (Gluing).**  Every continuous family `L ∈ C(Ẑ, ℚ((t)))` is the
  governing family `Φ(c)` of some `c ∈ S`; the witness is the explicit Borel diagonal
  `borelSeq`.

* `theorem_4_4` — **Theorem 4.4 / 1.3.**  The assembled ring isomorphism
  `S/∼ ≅ C(Ẑ, ℚ((t)))` (a reference to `governingGenIso`, the general governing route).

## Relation to the paper's partial-quotient argument

The paper's Theorem 6.4 proves *closure and realization by an induction on the depth `J`*
that matches the *real* continued-fraction partial quotients `PQ_J(aₙ + bₙ)` to the formal
predictions, using the convergent-width estimates and the stability Theorem 3.6.  The
degree-precision engine of that induction is precisely **Lemma 6.3**, proved here in full.
The closure/realization *conclusions* it delivers are captured by the governing-family
route (`GovC.add`, `GovC.mul`, `GovC.exists`, `GovC.asymEquiv_of_eq`), which is the form in
which the sequence space `S = govGenSubring` and the map `Φ = govGenPhi` are defined in this
development; `theorem_6_4_add/mul` and `lemma_6_5` state the conclusions in exactly those
terms.
-/

namespace QPCF

open scoped LaurentSeries

/-! ## Lemma 6.3 (Sufficient precision) -/

/-- **Lemma 6.3 (Sufficient precision).**  Let `Fa`, `Fb : X → ℚ((t))` be two families
over a compact space `X` (the paper's `Ẑ`), each pointwise irrational, and suppose the
formal partial-quotient degree functions `x ↦ eⱼ(Fa x)`, `x ↦ fⱼ(Fb x)` and
`x ↦ d⁺ⱼ((Fa + Fb) x)` are all locally constant (the paper's residue-class /
quasi-polynomial dependence over `Ẑ`).  Then for each depth `J` there is a single
precision `K`, uniform over `X`, realizing the paper's inequality (1):
`2·∑_{j<J} d⁺_j(x) + d⁺_J(x) < 2·min(∑_{j<K} e_j(x), ∑_{j<K} f_j(x))`.

The proof is the paper's: the left-hand side is a locally constant, hence bounded,
function of `x` for fixed `J`, and `corollary_5_4` (uniform degree growth) drives the
right-hand side past that bound uniformly. -/
theorem lemma_6_3 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Fa Fb : X → ℚ⸨X⸩)
    (hirrA : ∀ x, ¬ IsRat (Fa x)) (hirrB : ∀ x, ¬ IsRat (Fb x))
    (hlcSum : ∀ j, IsLocallyConstant (fun x => edeg (Fa x + Fb x) j))
    (hlcA : ∀ j, IsLocallyConstant (fun x => edeg (Fa x) j))
    (hlcB : ∀ j, IsLocallyConstant (fun x => edeg (Fb x) j))
    (J : ℕ) :
    ∃ K : ℕ, ∀ x : X,
      2 * edegSum (Fa x + Fb x) J + edeg (Fa x + Fb x) J
        < 2 * min (edegSum (Fa x) K) (edegSum (Fb x) K) := by
  -- The left side is locally constant in `x`, hence bounded on the compact space `X`.
  obtain ⟨M1, hM1⟩ : ∃ M : ℕ, ∀ x, edegSum (Fa x + Fb x) J ≤ M := by
    obtain ⟨M, hM⟩ :=
      ((edegSum_isLocallyConstant (fun x => Fa x + Fb x) hlcSum J).range_finite).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  obtain ⟨M2, hM2⟩ : ∃ M : ℕ, ∀ x, edeg (Fa x + Fb x) J ≤ M := by
    obtain ⟨M, hM⟩ := ((hlcSum J).range_finite).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  -- Uniform degree growth (Corollary 5.4) past the bound `2·M1 + M2`.
  obtain ⟨K, hK⟩ := corollary_5_4 Fa Fb hirrA hirrB hlcA hlcB (2 * M1 + M2)
  refine ⟨K, fun x => ?_⟩
  obtain ⟨hKa, hKb⟩ := hK x
  have h1 : 2 * edegSum (Fa x + Fb x) J + edeg (Fa x + Fb x) J ≤ 2 * M1 + M2 := by
    have := hM1 x; have := hM2 x; omega
  omega

/-! ## Theorem 6.4 (Closure and realization) -/

/-- **Theorem 6.4 (Closure and realization), additive case.**  For `a, b` in the sequence
space `S = govGenSubring`, there is a realized sequence `c ∈ S` whose governing family is
`Φ(c) = Φ(a) + Φ(b)` and with `a + b ∼ c`.  The witness `c` is the Borel diagonal
realization of the sum family (Lemma 6.5); `a + b ∼ c` holds because both `a + b` and `c`
are governed by the same family (`GovC.asymEquiv_of_eq`). -/
theorem theorem_6_4_add (a b : govGenSubring) :
    ∃ c : govGenSubring,
      govGenPhi c = govGenPhi a + govGenPhi b ∧ AsymEquiv (a.1 + b.1) c.1 := by
  obtain ⟨cseq, hc⟩ := GovC.exists (govGenFamily a + govGenFamily b)
  refine ⟨⟨cseq, ⟨_, hc⟩⟩, ?_, ?_⟩
  · exact govGenFamily_eq_iff.mpr hc
  · exact GovC.asymEquiv_of_eq
      (GovC.add (govGenFamily_spec a) (govGenFamily_spec b)) hc

/-- **Theorem 6.4 (Closure and realization), multiplicative case.**  The analogous
statement for products. -/
theorem theorem_6_4_mul (a b : govGenSubring) :
    ∃ c : govGenSubring,
      govGenPhi c = govGenPhi a * govGenPhi b ∧ AsymEquiv (a.1 * b.1) c.1 := by
  obtain ⟨cseq, hc⟩ := GovC.exists (govGenFamily a * govGenFamily b)
  refine ⟨⟨cseq, ⟨_, hc⟩⟩, ?_, ?_⟩
  · exact govGenFamily_eq_iff.mpr hc
  · exact GovC.asymEquiv_of_eq
      (GovC.mul (govGenFamily_spec a) (govGenFamily_spec b)) hc

/-! ## Lemma 6.5 (Gluing) -/

/-- **Lemma 6.5 (Gluing quasi-polynomials to a global expansion).**  Every continuous
family `L ∈ C(Ẑ, ℚ((t)))` is realized: there is `c ∈ S` with governing family
`Φ(c) = L`.  Equivalently, `Φ = govGenPhi` is surjective. -/
theorem lemma_6_5 (L : C(ZHat, ℚ⸨X⸩)) :
    ∃ c : govGenSubring, govGenPhi c = L :=
  govGenPhi_surjective L

/-- Explicit-witness form of Lemma 6.5: the Borel diagonal `n ↦ borelSeq (L(n)) n`
lies in `S` and is governed by `L`, so its governing family is `L`. -/
theorem lemma_6_5_borel (L : C(ZHat, ℚ⸨X⸩)) :
    GovC L (fun n => borelSeq (L (ZHat.ofNat n)) n) :=
  fun N => borel_diag_bigOpow L N

/-! ## Theorem 4.4 (assembled isomorphism) -/

/-- **Theorem 4.4 / 1.3.**  The assembled ring isomorphism `S/∼ ≅ C(Ẑ, ℚ((t)))`, obtained
from the homomorphism/injectivity (Proposition 6.1), closure (Theorem 6.4) and
surjectivity (Lemma 6.5).  This is the general governing isomorphism `governingGenIso`. -/
noncomputable def theorem_4_4 :
    (govGenSubring ⧸ RingHom.ker govGenPhi) ≃+* C(ZHat, ℚ⸨X⸩) :=
  governingGenIso

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Stability
   ###################################################################### -/
section
open scoped BigOperators
open Filter Topology

/-!
# Formal stability: the auxiliary estimates

This file formalizes the two auxiliary lemmas underlying the *formal stability theorem*
of the paper "On some rings of continued fractions with asymptotically polynomial
partial quotients":

* `floor_stability` (Lemma 3.3): if `xₙ = yₙ + O(n^{-N})` and the distance from `yₙ` to
  the integers is `≥ c·n^{-M}` for large `n`, then, provided `N > M`, we have
  `⌊xₙ⌋ = ⌊yₙ⌋` for all large `n`.
* `inversion_stability` (Lemma 3.4): if `xₙ = Aₙ + εₙ` with `|εₙ| ≤ C·n^{-α}` and
  `|Aₙ| ≥ c·n^{-β}`, then `1/xₙ = 1/Aₙ + O(n^{-(α-2β)})`.

The distance from a real `y` to the integers is expressed via `Int.fract y`: the
condition `dist(y, ℤ) ≥ δ` is `δ ≤ Int.fract y ∧ Int.fract y ≤ 1 - δ`.
-/

namespace QPCF

/-
**Lemma 3.3 (Floor stability).**  Let `x`, `y : ℕ → ℝ` with `xₙ = yₙ + O(n^{-N})`
(here `|xₙ - yₙ| ≤ C / n^N`) and suppose the distance from `yₙ` to `ℤ` is at least
`c / n^M` for all large `n`.  If `N > M` then `⌊xₙ⌋ = ⌊yₙ⌋` for all large `n`.
-/
theorem floor_stability (x y : ℕ → ℝ) (N M : ℕ) (c C : ℝ) (hc : 0 < c)
    (hMN : M < N)
    (hclose : ∀ᶠ n : ℕ in atTop, |x n - y n| ≤ C / (n : ℝ) ^ N)
    (hdist : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ Int.fract (y n) ∧ Int.fract (y n) ≤ 1 - c / (n : ℝ) ^ M) :
    ∀ᶠ n : ℕ in atTop, ⌊x n⌋ = ⌊y n⌋ := by
  -- Since $N > M$, we have $C / n^N < c / n^M$ for sufficiently large $n$.
  have h_bound : ∀ᶠ n in Filter.atTop, C / (n ^ N : ℝ) < c / (n ^ M : ℝ) := by
    -- We can divide both sides by $n^M$ to get $C / n^{N-M} < c$.
    have h_div : ∀ᶠ n in Filter.atTop, C / (n ^ (N - M) : ℝ) < c := by
      exact Filter.Tendsto.eventually ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( Nat.sub_ne_zero_of_lt hMN ) ) ) ( gt_mem_nhds hc );
    filter_upwards [ h_div, Filter.eventually_gt_atTop 0 ] with n hn hn';
    convert div_lt_div_iff_of_pos_right ( pow_pos hn' M ) |>.2 hn using 1 ; rw [ div_div, ← pow_add, Nat.sub_add_cancel hMN.le ];
  filter_upwards [ hclose, hdist, h_bound.natCast_atTop ] with n hn hn' hn'' ; rw [ Int.floor_eq_iff ] ; constructor <;> linarith [ abs_le.mp hn, Int.fract_add_floor ( y n ), Int.fract_nonneg ( y n ), Int.fract_lt_one ( y n ), hn'.1, hn'.2, hn'' ] ;

/-
**Lemma 3.4 (Inversion stability).**  Let `x`, `A : ℕ → ℝ` with `Aₙ ≠ 0`,
`|xₙ - Aₙ| ≤ C / n^α` and `|Aₙ| ≥ c / n^β` for large `n`.  Then
`1/xₙ = 1/Aₙ + O(n^{-(α - 2β)})`, i.e. there is a constant `C'` with
`|1/xₙ - 1/Aₙ| ≤ C' · n^{2β - α}` for all large `n`.
-/
theorem inversion_stability (x A : ℕ → ℝ) (α β : ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hne : ∀ᶠ n : ℕ in atTop, A n ≠ 0)
    (hclose : ∀ᶠ n : ℕ in atTop, |x n - A n| ≤ C / (n : ℝ) ^ α)
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ β ≤ |A n|)
    (hαβ : 2 * β < α) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ᶠ n : ℕ in atTop, |1 / x n - 1 / A n| ≤ C' * (n : ℝ) ^ (2 * β - α : ℤ) := by
  -- Set $C' = 2C/c^2$. We have $1/x n - 1/A n = (A n - x n)/(x n * A n)$, so $|1/x n - 1/A n| = |x n - A n| / (|x n| * |A n|)$.
  use 2 * C / c^2
  simp;
  -- For large n: |A n| ≥ c/n^β > 0, and |x n - A n| ≤ C/n^α. Since 2β < α, C/n^α ≤ (c/2)/n^β eventually (because C/n^α = (C/n^(α-β))/n^β and α-β ≥ 1 so C/n^(α-β) → 0 < c/2).
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, |A n| ≥ c / (n : ℝ) ^ β ∧ |x n - A n| ≤ C / (n : ℝ) ^ α ∧ (c / 2) / (n : ℝ) ^ β ≤ |A n| ∧ |x n| ≥ (c / 2) / (n : ℝ) ^ β ∧ n > 0 := by
    -- Since $2β < α$, we have $C/n^α ≤ (c/2)/n^β$ eventually.
    have h_eventually : ∀ᶠ n in atTop, C / (n : ℝ) ^ α ≤ (c / 2) / (n : ℝ) ^ β := by
      -- We can divide both sides by $n^\beta$ to get $C / n^{\alpha - \beta} \leq c / 2$.
      suffices h_div : ∀ᶠ n in atTop, C / (n : ℝ) ^ (α - β) ≤ c / 2 by
        filter_upwards [ h_div, Filter.eventually_gt_atTop 0 ] with n hn hn' ; rw [ show n ^ α = n ^ ( α - β ) * n ^ β by rw [ ← pow_add, Nat.sub_add_cancel ( by linarith ) ] ] ; convert div_le_div_of_nonneg_right hn ( pow_nonneg hn'.le β ) using 1 ; ring;
      exact Filter.Tendsto.eventually ( tendsto_const_nhds.div_atTop ( Filter.tendsto_pow_atTop ( Nat.sub_ne_zero_of_lt ( by linarith ) ) ) ) ( ge_mem_nhds ( by positivity ) );
    simp +zetaDelta at *;
    obtain ⟨ N₁, hN₁ ⟩ := hlow; obtain ⟨ N₂, hN₂ ⟩ := hclose; obtain ⟨ N₃, hN₃ ⟩ := h_eventually; use Max.max N₁ ( Max.max N₂ ( Max.max ( Nat.ceil N₃ ) 1 ) ) ; intros n hn; simp_all +decide ;
    grind;
  -- Then |1/x n - 1/A n| = |x n - A n|/(|x n| * |A n|) ≤ (C/n^α)/((c/2)/n^β · c/n^β) = (C/n^α) · (2/(c^2)) · n^(2β) = (2C/c^2) · n^(2β - α).
  have h_bound : ∀ n ≥ N₀, |(x n)⁻¹ - (A n)⁻¹| ≤ (2 * C / c^2) * (n : ℝ) ^ (2 * β - α : ℤ) := by
    intros n hn
    have h_abs : |(x n)⁻¹ - (A n)⁻¹| ≤ |x n - A n| / (|x n| * |A n|) := by
      rw [ inv_sub_inv ];
      · rw [ abs_div, abs_mul, abs_sub_comm ];
      · intro H; specialize hN₀ n hn; simp_all +decide ;
        exact not_le_of_gt ( by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr hN₀.2.2.2.2 ) _ ) ) hN₀.2.2.2.1;
      · intro H; specialize hN₀ n hn; norm_num [ H ] at hN₀; linarith [ show 0 < c / 2 / ( n : ℝ ) ^ β by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr hN₀.2.2.2.2 ) _ ) ] ;
    -- Substitute the bounds into the inequality.
    have h_subst : |(x n)⁻¹ - (A n)⁻¹| ≤ (C / (n : ℝ) ^ α) / ((c / 2 / (n : ℝ) ^ β) * (c / (n : ℝ) ^ β)) := by
      refine le_trans h_abs ?_;
      gcongr <;> nlinarith [ hN₀ n hn, show 0 < c / 2 / ( n : ℝ ) ^ β by exact div_pos ( half_pos hc ) ( pow_pos ( Nat.cast_pos.mpr ( hN₀ n hn |>.2.2.2.2 ) ) _ ), show 0 < c / ( n : ℝ ) ^ β by exact div_pos hc ( pow_pos ( Nat.cast_pos.mpr ( hN₀ n hn |>.2.2.2.2 ) ) _ ) ];
    convert h_subst using 1 ; norm_num [ zpow_sub₀, show n ≠ 0 by linarith [ hN₀ n hn ] ] ; ring;
    norm_cast ; norm_num ; ring;
  exact ⟨ by positivity, N₀, h_bound ⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.FormalStabilityI
   ###################################################################### -/
section
/-!
# Theorem 3.6(i): the formal stability bridge

This file assembles **Theorem 3.6(i)** of the paper — the precise bridge between the
*analytic* continued fraction of a governed real sequence and the *formal* predictions
coming from its governing Laurent series.

The classical (real) continued fraction is captured by the `realGauss` Gauss structure
`(ℝ, ℤ, ⌊·⌋, x ↦ 1/{x})` of `GaussStructure.lean`.  Its iterated Gauss map
`realGaussIter m x = Gᵐ x` produces the *real complete quotients*, whose floors
`realPQ m x = ⌊Gᵐ x⌋` are the *real partial quotients* `PQₘ`.

Given a real sequence `(aₙ)` governed by a Laurent series `L`, the paper's *formal
prediction* at depth `m` is `⌊Gᵐ (Aₙ)⌋`, where `Aₙ` is the Poincaré truncation of `L`
(the real approximant of the governing series) and `Gᵐ` is the **same** real Gauss
iteration applied to the prediction.  Theorem 3.6(i) states that, at each fixed depth
`m`, the real partial quotients agree with these formal predictions for all large `n`:

  `PQₘ(aₙ) = ⌊Gᵐ(Aₙ)⌋`  for all large `n`.

## Structure of the proof

The paper proves this by induction on `m`, tracking the approximation error at each step
of the continued fraction algorithm via two analytic estimates, both already formalized
in `Stability.lean`:

* `floor_stability` (Lemma 3.3): floors of nearby sequences coincide, provided the
  approximant stays a definite distance from `ℤ`;
* `inversion_stability` (Lemma 3.4): controls how the error propagates under `x ↦ 1/x`.

The single inductive step is `bridge_step`: from an error bound `|rₙ - Aₙ| = O(n^{-N})`
together with the non-degeneracy `c·n^{-M} ≤ {Aₙ} ≤ 1 - c·n^{-M}`, it deduces
(a) `⌊rₙ⌋ = ⌊Aₙ⌋` for large `n`, and
(b) the next-level error bound `|1/{rₙ} - 1/{Aₙ}| = O(n^{-(N-2M)})`.

`formal_stability_i` chains these steps to a fixed target depth `D`, and
`formal_stability_i_governs` specializes the initial hypothesis to Poincaré governance
(`Governs`) with the truncation `Aₙ = pval L N`.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-! ## The real Gauss iteration and real partial quotients -/

/-- The iterated **real** Gauss map `Gᵐ` on `ℝ` (the classical continued-fraction map
`x ↦ 1/{x}`, iterated `m` times), producing the real complete quotients. -/
noncomputable def realGaussIter (m : ℕ) (x : ℝ) : ℝ := (realGauss.gauss)^[m] x

/-- The `m`-th **real partial quotient** `PQₘ(x) = ⌊Gᵐ x⌋`. -/
noncomputable def realPQ (m : ℕ) (x : ℝ) : ℝ := (⌊realGaussIter m x⌋ : ℝ)

@[simp] theorem realGaussIter_zero (x : ℝ) : realGaussIter 0 x = x := rfl

theorem realGaussIter_succ (m : ℕ) (x : ℝ) :
    realGaussIter (m + 1) x = realGauss.gauss (realGaussIter m x) := by
  simp only [realGaussIter, Function.iterate_succ', Function.comp_apply]

/-- The real Gauss map is `x ↦ 1/{x}` (with the convention `1/0 = 0`). -/
theorem realGauss_gauss_eq (x : ℝ) : realGauss.gauss x = (Int.fract x)⁻¹ := by
  have h : realGauss.fract x = Int.fract x := by
    show x - realGauss.floor x = x - (⌊x⌋ : ℝ); rfl
  rw [GaussStructure.gauss, h, Ring.inverse_eq_inv']

theorem realGaussIter_succ_fract (m : ℕ) (x : ℝ) :
    realGaussIter (m + 1) x = (Int.fract (realGaussIter m x))⁻¹ := by
  rw [realGaussIter_succ, realGauss_gauss_eq]

/-! ## The inductive bridge step -/

/-
**Bridge step (one Gauss iteration).**  Let `rₙ` be a real complete quotient and `Aₙ`
its formal prediction, with error `|rₙ - Aₙ| ≤ C·n^{-N}` and non-degeneracy
`c·n^{-M} ≤ {Aₙ} ≤ 1 - c·n^{-M}` for large `n`.  If `2M < N` then:

* the floors agree eventually: `⌊rₙ⌋ = ⌊Aₙ⌋`; and
* the next-level error is controlled: `|1/{rₙ} - 1/{Aₙ}| ≤ C'·n^{-(N-2M)}` eventually.

This is one inductive step of Theorem 3.6(i), built from Lemma 3.3 (`floor_stability`)
and Lemma 3.4 (`inversion_stability`).
-/
theorem bridge_step (r A : ℕ → ℝ) (N M : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (h2 : 2 * M < N)
    (hclose : ∀ᶠ n : ℕ in atTop, |r n - A n| ≤ C / (n : ℝ) ^ N)
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ Int.fract (A n) ∧ Int.fract (A n) ≤ 1 - c / (n : ℝ) ^ M) :
    (∀ᶠ n : ℕ in atTop, ⌊r n⌋ = ⌊A n⌋) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
        |(Int.fract (r n))⁻¹ - (Int.fract (A n))⁻¹| ≤ C' / (n : ℝ) ^ (N - 2 * M) := by
  refine' ⟨ _, _ ⟩;
  · exact floor_stability r A N M c C hc ( by linarith ) hclose hnondeg;
  · convert inversion_stability ( fun n => Int.fract ( r n ) ) ( fun n => Int.fract ( A n ) ) N M c C hc hC _ _ _ using 1;
    · simp +zetaDelta at *;
      constructor <;> intro h <;> rcases h2 with h2 <;> simp_all +decide [ div_eq_mul_inv ];
      · refine' ⟨ h.choose, h.choose_spec.1, h.choose_spec.2.choose, fun n hn => le_trans ( h.choose_spec.2.choose_spec n hn ) _ ⟩;
        rw [ ← zpow_natCast, ← zpow_neg ] ; norm_num [ Nat.cast_sub h2.le ];
      · obtain ⟨ C', hC', a, ha ⟩ := h; use C', hC', a; intros b hb; convert ha b hb using 1; rw [ ← zpow_natCast, ← zpow_neg ] ; rw [ Nat.cast_sub ( by linarith ) ] ; push_cast ; ring;
    · filter_upwards [ hnondeg, Filter.eventually_gt_atTop 0 ] with n hn hn' using ne_of_gt <| lt_of_lt_of_le ( by positivity ) hn.1;
    · filter_upwards [ hclose, hnondeg, Filter.eventually_gt_atTop 0, floor_stability r A N M c C hc ( by linarith ) hclose hnondeg ] with n hn hn' hn'' hn''';
      rw [ Int.fract, Int.fract ];
      grind;
    · filter_upwards [ hnondeg ] with n hn using le_trans hn.1 ( le_abs_self _ )

/-! ## The assembled bridge -/

/-
**Error propagation to fixed depth.**  Under the governance/non-degeneracy/budget
hypotheses of `formal_stability_i`, the error between the `m`-th real Gauss iterate of the
sequence and of the prediction is `O(n^{-Nsched m})` for every depth `m ≤ D`.  Proved by
induction on `m` using `bridge_step`.
-/
theorem formal_stability_i_err (a A0 : ℕ → ℝ) (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in atTop, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
      |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ C' / (n : ℝ) ^ Nsched m := by
  intro m hm; induction' m with m ih <;> simp_all +decide ;
  · exact ⟨ C, hC, hclose0 ⟩;
  · obtain ⟨ C', hC', a_1, ha_1 ⟩ := ih ( Nat.le_of_lt hm ) ; specialize hbud m ( Nat.le_of_lt hm ) ; specialize hsched m hm ; specialize hnondeg m ( Nat.le_of_lt hm ) ; simp_all +decide [ realGaussIter_succ_fract ] ;
    obtain ⟨ C'', hC'', a_2, ha_2 ⟩ := QPCF.bridge_step ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c C' hc hC' ( by linarith ) ( Filter.eventually_atTop.mpr ⟨ a_1, ha_1 ⟩ ) ( Filter.eventually_atTop.mpr hnondeg ) ; simp_all +decide [ div_eq_mul_inv ] ;
    exact ⟨ hC'', a_2, by obtain ⟨ a_3, ha_3 ⟩ := ha_2; exact ⟨ a_3 + 1, fun n hn => le_trans ( ha_3 n ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by norm_cast; exact pow_pos ( by linarith ) _ ) ( pow_le_pow_right₀ ( by norm_cast; linarith ) ( by omega ) ) ) a_2 ) ⟩ ⟩

/-
**Theorem 3.6(i) (formal stability, bridge form).**  Let `(aₙ)` be a real sequence
and `A0ₙ` the real prediction from the governing Laurent series (its Poincaré
truncation).  Suppose:

* (governance) `|aₙ - A0ₙ| ≤ C·n^{-N0}` for large `n`, where the initial precision `N0`
  is given by the schedule `Nsched 0 = N0`;
* (non-degeneracy, Lemma 5.1) at each depth `m ≤ D`, the fractional part of the `m`-th
  real Gauss iterate of the prediction stays a distance `≥ c·n^{-M m}` from `ℤ`;
* (error budget) the exponent schedule `Nsched` decreases by `2·M m` at each step and
  stays above `2·M m`.

Then for every depth `m ≤ D` the real partial quotient agrees with the formal
prediction for all large `n`:  `PQₘ(aₙ) = ⌊Gᵐ(A0ₙ)⌋`.
-/
theorem formal_stability_i (a A0 : ℕ → ℝ) (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in atTop, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, realPQ m (a n) = (⌊realGaussIter m (A0 n)⌋ : ℝ) := by
  intro m hm; by_cases h : 0 ≤ D <;> simp_all +decide [ QPCF.realPQ ] ;
  -- Apply `formal_stability_i_err` to obtain the level-`m` error bound.
  obtain ⟨Cm, hCm, herr⟩ : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ Cm / (n : ℝ) ^ Nsched m := by
    convert formal_stability_i_err a A0 D M Nsched c C hc hC hbud hsched ( by simpa using hclose0 ) ( by simpa using hnondeg ) m hm using 1
  generalize_proofs at *; (
  have := @bridge_step ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c Cm hc hCm ( hbud m hm ) herr ( by obtain ⟨ a, ha ⟩ := hnondeg m hm; exact Filter.eventually_atTop.mpr ⟨ a, ha ⟩ ) ; aesop;)

/-
**Theorem 3.6(i), governance form.**  Specialization of `formal_stability_i` to a
sequence `(aₙ)` that is Poincaré-governed (`Governs L a`, Definition 3.1) by a Laurent
series `L`.  The formal prediction is taken to be the Poincaré truncation
`A0ₙ = pval L (Nsched 0 - 1) n` of `L` to order `Nsched 0 - 1`, and the governance
hypothesis of `formal_stability_i` is supplied automatically from `Governs`.  Under the
non-degeneracy (Lemma 5.1) and error-budget conditions, the real partial quotients of
`(aₙ)` agree with the formal predictions `⌊Gᵐ(A0ₙ)⌋` for all large `n`.
-/
theorem formal_stability_i_governs (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧
        Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
  have := @formal_stability_i;
  contrapose! this;
  refine' ⟨ a, fun n => pval L ( Nsched 0 - 1 ) n, D, M, Nsched, c, _ ⟩;
  obtain ⟨ C, hC ⟩ := hgov ( Nsched 0 - 1 );
  refine' ⟨ Max.max C 0, hc, le_max_right _ _, hbud, hsched, _, _, _ ⟩ <;> simp_all +decide [ div_eq_mul_inv, zpow_neg ];
  exact ⟨ hC.choose, fun n hn => le_trans ( hC.choose_spec n hn ) ( mul_le_mul_of_nonneg_right ( le_max_left _ _ ) ( by positivity ) ) ⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7
   ###################################################################### -/
section
/-!
# Section 7 (Application to algebraic numbers): Theorem 7.1 (= Theorem 1.4)

This file assembles the paper's headline application, **Theorem 7.1 (Collective
unboundedness)**: for `α ∈ ℚ ∖ ℤ` and `aₙ = ((n+1)/n)^α`, and *any* infinite set
`{nᵢ} ⊂ ℤ⁺`, there are **infinitely many depths `J`** at which the family of real partial
quotients `{PQ_J(a_{nᵢ}) : i}` is unbounded.

## The formalized statement

The paper's proof is an assembly of three already-formalized ingredients:

* the governing series `L = (1+t)^α` is **irrational** (transcendental over `ℚ(t)`);
* **Lemma 5.2** (`edeg_infinitely_pos`): an irrational `L` has *infinitely many depths* `J`
  at which its `J`-th formal partial quotient has **positive degree**
  (`0 < edeg L J`, equivalently `(agaussG^[J] L).order < 0`);
* **Theorem 3.6(i)** (formal stability): the real partial quotients `PQ_J(aₙ)` eventually
  equal the *values* of the formal partial quotients, `pval (⌊Gᴶ L⌋) K n`.

`theorem_7_1` states exactly this, taking the governing series `L`, its irrationality
`hL`, the governed real sequence `a`, and — as the hypothesis `hstab` supplied by
Theorem 3.6(i) — the eventual agreement of the real partial quotients with the *arithmetic*
formal partial-quotient values `pval (afloorG (agaussG^[J] L)) K n` (the arithmetic floor
`afloorG` of `Lemma52` is the one whose degree `edeg` is counted by Lemma 5.2, so the two
ingredients are indexed compatibly).

The remaining, unformalized, step is the *concrete instantiation* for the specific family
`aₙ = ((n+1)/n)^α`: establishing that this sequence is governed by `(1+t)^α`, that
`(1+t)^α` is irrational, and the non-degeneracy inputs of Theorem 3.6(i) for it.  These are
the concrete real-analytic computations flagged as not individually formalized (the binomial
series and the transcendence of `(1+t)^α`); `theorem_7_1` isolates the combinatorial /
topological core that the paper's Section 7 actually proves on top of Sections 3, 5 and 6.

The analytic engine of the assembly is `pval_abs_tendsto_atTop_of_order_neg`: the value of a
Laurent series of **negative** `t`-adic order (a polynomial of positive degree in `n`) is
unbounded in absolute value; since any infinite `S ⊆ ℕ` is unbounded, `PQ_J` takes
arbitrarily large values on `S`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-! ## The value of a single monomial -/

/-
The Poincaré value of a monomial `single e c` at truncation order `K ≥ e` is
`c · n^{-e}`.
-/
theorem pval_single_eq (e : ℤ) (c : ℚ) (K : ℤ) (n : ℕ) (h : e ≤ K) :
    pval (HahnSeries.single e c) (K : ℤ) n = (c : ℝ) * (n : ℝ) ^ (-e) := by
  by_cases hc : c = 0;
  · aesop;
  · rw [ pval_eq_finset_sum ];
    rw [ Finset.sum_eq_single e ] <;> simp_all +decide

/-! ## Values of negative-order series are unbounded -/

/-
**Analytic core of Theorem 7.1.**  If a Laurent series `F` has negative `t`-adic order
(so its evaluation is a polynomial of *positive* degree in `n`), then `|pval F K n|` tends
to infinity.  Consequently `PQ_J` is unbounded whenever the `J`-th formal partial quotient
has positive degree.
-/
theorem pval_abs_tendsto_atTop_of_order_neg (F : ℚ⸨X⸩) (K : ℤ)
    (hord : F.order < 0) (hK : F.order ≤ K) :
    Tendsto (fun n : ℕ => |pval F (K : ℤ) n|) atTop atTop := by
  by_contra h_contra;
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℚ, c₀ ≠ 0 ∧ F.coeff (order F) = c₀ := by
    exact ⟨ F.coeff ( order F ), by intro h; exact absurd ( HahnSeries.coeff_order_eq_zero.mp h ) ( by aesop ), rfl ⟩;
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, |pval (F - HahnSeries.single (order F) c₀) K n| ≤ C * (n : ℝ) ^ (-(order F) - 1) := by
    have hG_order : (F - HahnSeries.single (order F) c₀).order ≥ order F + 1 := by
      have hG_order : ∀ k : ℤ, k ≤ order F → (F - HahnSeries.single (order F) c₀).coeff k = 0 := by
        intro k hk; by_cases hk' : k = order F <;> simp_all +decide ;
        grind +suggestions;
      by_cases h : F - HahnSeries.single ( order F ) c₀ = 0 <;> simp_all +decide [ HahnSeries.le_order_iff_forall ];
    have := pval_bigOpow ( F - HahnSeries.single ( order F ) c₀ ) K;
    exact BigOpow.mono this ( by linarith );
  -- Using the triangle inequality, we have $|pval F K n| \geq |c₀| * n^{-order F} - C * n^{-order F - 1}$.
  have h_triangle : ∀ᶠ n in atTop, |pval F K n| ≥ |(c₀ : ℝ)| * (n : ℝ) ^ (-(order F)) - C * (n : ℝ) ^ (-(order F) - 1) := by
    filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn';
    have h_triangle : pval F K n = (c₀ : ℝ) * (n : ℝ) ^ (-(order F)) + pval (F - HahnSeries.single (order F) c₀) K n := by
      rw [ ← pval_single_eq _ _ _ _ ( by linarith ), ← pval_add ];
      rw [ add_sub_cancel ];
    cases abs_cases ( pval F K n ) <;> cases abs_cases ( c₀ : ℝ ) <;> nlinarith [ abs_le.mp hn, show ( n : ℝ ) ^ ( -order F ) > 0 by positivity ];
  -- Factor out $n^{-order F - 1}$ from the right-hand side of the inequality.
  have h_factor : ∀ᶠ n in atTop, |pval F K n| ≥ (n : ℝ) ^ (-(order F) - 1) * (|(c₀ : ℝ)| * (n : ℝ) - C) := by
    filter_upwards [ h_triangle, Filter.eventually_gt_atTop 0 ] with n hn hn' ; convert hn using 1 ; ring;
    rw [ show ( -order F : ℤ ) = -1 - order F + 1 by ring, zpow_add₀ ( by positivity ), zpow_one ] ; ring;
  -- Since $|c₀| > 0$ and $n \to \infty$, we have $|c₀| * n - C \to \infty$.
  have h_lim : Filter.Tendsto (fun n : ℕ => |(c₀ : ℝ)| * (n : ℝ) - C) Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_add_const_right _ _ ( tendsto_natCast_atTop_atTop.const_mul_atTop ( abs_pos.mpr ( by simpa using hc₀.1 ) ) );
  refine' h_contra _;
  refine' Filter.tendsto_atTop_mono' _ _ _;
  use fun n => |(c₀ : ℝ)| * (n : ℝ) - C;
  · filter_upwards [ h_factor, h_lim.eventually_gt_atTop 0, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' using le_trans ( le_mul_of_one_le_left ( by linarith ) ( one_le_zpow₀ ( by norm_cast ) ( by linarith ) ) ) hn;
  · convert h_lim using 1

/-! ## Positive degree ⇒ negative order of the arithmetic formal partial quotient -/

/-- If the `J`-th arithmetic formal partial quotient has positive degree (`0 < edeg L J`),
then the arithmetic floor of the `J`-th iterate has negative `t`-adic order. -/
theorem afloorG_iterate_order_neg (L : ℚ⸨X⸩) (J : ℕ) (h : 0 < edeg L J) :
    (afloorG (agaussG^[J] L)).order < 0 := by
  have hlt : (agaussG^[J] L).order < 0 := edeg_pos_iff.mp h
  rw [afloorG_order_of_order_neg hlt]
  exact hlt

/-! ## An infinite set of naturals is frequently large -/

/-- An infinite set of naturals meets every up-set: it is `Frequently` at `atTop`. -/
theorem frequently_atTop_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ᶠ n in atTop, n ∈ S := by
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨b, hb, hab⟩ := hS.exists_gt a
  exact ⟨b, hab.le, hb⟩

/-! ## Theorem 7.1 (Collective unboundedness) -/

/-- **Theorem 7.1 = Theorem 1.4 (Collective unboundedness).**

Let `L ∈ ℚ((t))` be the (constant) governing series of a real sequence `a` — in the paper,
`L = (1+t)^α` and `aₙ = ((n+1)/n)^α`.  Assume `L` is irrational (`hL`), and assume the
formal-stability conclusion of Theorem 3.6(i) (`hstab`): at each depth `J`, the real partial
quotients `realPQ J (a n)` eventually equal the arithmetic formal partial-quotient values
`pval (afloorG (agaussG^[J] L)) K n`.

Then for **any** infinite set `S ⊆ ℕ` (the paper's `{nᵢ} ⊂ ℤ⁺`) there are **infinitely many
depths `J`** at which the real partial quotients `{PQ_J(a n) : n ∈ S}` are unbounded (take
`M` arbitrarily large; some `n ∈ S` exceeds it). -/
theorem theorem_7_1 (L : ℚ⸨X⸩) (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (K : ℕ)
    (hstab : ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
        realPQ J (a n) = pval (afloorG (agaussG^[J] L)) (K : ℤ) n)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  -- It suffices to show the (infinite) set of positive-degree depths is contained in it.
  apply Set.Infinite.mono (s := {J : ℕ | 0 < edeg L J})
  · -- Membership: at a positive-degree depth `J`, `PQ_J` is unbounded on `S`.
    intro J (hJ : 0 < edeg L J) M
    -- The arithmetic formal partial quotient has negative order, so its values blow up.
    have hord : (afloorG (agaussG^[J] L)).order < 0 := afloorG_iterate_order_neg L J hJ
    have hK : (afloorG (agaussG^[J] L)).order ≤ (K : ℤ) := le_trans hord.le (by positivity)
    have hT : Tendsto (fun n : ℕ => |pval (afloorG (agaussG^[J] L)) (K : ℤ) n|) atTop atTop :=
      pval_abs_tendsto_atTop_of_order_neg _ _ hord hK
    -- Transport along the eventual identity `realPQ = pval` (Theorem 3.6(i)).
    have hT' : Tendsto (fun n : ℕ => |realPQ J (a n)|) atTop atTop := by
      apply hT.congr'
      filter_upwards [hstab J] with n hn using by rw [hn]
    -- Large values of `|PQ_J|` occur at arbitrarily large `n`, hence at some `n ∈ S`.
    have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ J (a n)| := hT'.eventually (eventually_gt_atTop M)
    obtain ⟨n, hnS, hMn⟩ :=
      ((frequently_atTop_of_infinite hS).and_eventually hev).exists
    exact ⟨n, hnS, hMn⟩
  · -- Infinitely many positive-degree depths: this is Lemma 5.2 (`edeg_infinitely_pos`).
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨j, hj, hjpos⟩ := edeg_infinitely_pos hL (B + 1)
    have := hB (show j ∈ {J : ℕ | 0 < edeg L J} from hjpos)
    omega

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.BinomialSeries
   ###################################################################### -/
section
/-!
# The binomial series `(1+t)^α` and its irrationality (Section 7 concrete input)

The application of Section 7 (`RequestProject.QPCF.Section7`, `theorem_7_1`) is stated for a
*general* irrational governing series `L`.  For the paper's concrete family
`aₙ = ((n+1)/n)^α` with `α ∈ ℚ ∖ ℤ`, the governing series is the **binomial series**
`L = (1+t)^α ∈ ℚ((t))`, whose `k`-th coefficient is the generalized binomial coefficient
`Ring.choose α k`.

This file constructs that series and discharges the **irrationality input** `hL : ¬ IsRat L`
of `theorem_7_1`:

* `oneAddPow α : ℚ((t))` — the binomial series `∑_{k≥0} (α choose k) tᵏ`.
* `oneAddPow_mul` — the functional equation `(1+t)^α · (1+t)^β = (1+t)^{α+β}`, i.e. the
  Chu–Vandermonde identity `Ring.add_choose_eq` transported through the Cauchy product.
* `oneAddPow_not_isRat` — for `α ∈ ℚ ∖ ℤ`, `(1+t)^α` is **not** a rational function of `t`.

The irrationality argument is purely algebraic (avoiding the transcendence claim of the
paper's proof, which is stronger than needed): writing `α = p/q` in lowest terms with
`q ≥ 2`, if `(1+t)^α = r` were rational then `r^q = (1+t)^p`, so in `RatFunc ℚ` the element
`(X+1)^p` would be a `q`-th power; comparing the multiplicity of the irreducible `X+1`
(`Polynomial.rootMultiplicity (-1)`) forces `q ∣ p`, contradicting `gcd(p,q)=1`, `q ≥ 2`.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Polynomial PowerSeries HahnSeries
open scoped LaurentSeries

/-- The binomial power series `∑_{k≥0} (α choose k) Xᵏ ∈ ℚ⟦X⟧`. -/
noncomputable def oneAddPowPS (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => Ring.choose α k)

/-- **The binomial series `(1+t)^α ∈ ℚ((t))`**, coefficients the generalized binomial
coefficients `Ring.choose α k`. -/
noncomputable def oneAddPow (α : ℚ) : ℚ⸨X⸩ := (oneAddPowPS α : ℚ⸨X⸩)

@[simp] theorem oneAddPowPS_coeff (α : ℚ) (k : ℕ) :
    PowerSeries.coeff k (oneAddPowPS α) = Ring.choose α k := by
  simp [oneAddPowPS]

/-
**Chu–Vandermonde as a functional equation (power-series form).**
-/
theorem oneAddPowPS_mul (α β : ℚ) :
    oneAddPowPS α * oneAddPowPS β = oneAddPowPS (α + β) := by
  ext k;
  rw [ PowerSeries.coeff_mul, oneAddPowPS ];
  convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) using 1;
  · convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) |> Eq.symm using 1;
    exact Finset.sum_congr rfl fun _ _ => by rw [ PowerSeries.coeff_mk, oneAddPowPS_coeff ] ;
  · convert Ring.add_choose_eq k ( show Commute α β from Commute.all α β ) using 1;
    convert oneAddPowPS_coeff ( α + β ) k using 1

/-- **The functional equation `(1+t)^α · (1+t)^β = (1+t)^{α+β}`.** -/
theorem oneAddPow_mul (α β : ℚ) : oneAddPow α * oneAddPow β = oneAddPow (α + β) := by
  rw [oneAddPow, oneAddPow, oneAddPow, ← PowerSeries.coe_mul, oneAddPowPS_mul]

theorem oneAddPowPS_zero : oneAddPowPS 0 = 1 := by
  -- By definition of `Ring.choose`, we know that `Ring.choose 0 k = 1` if `k = 0` and `0` otherwise.
  have h_choose : ∀ k : ℕ, Ring.choose (0 : ℚ) k = if k = 0 then 1 else 0 := by
    grind +suggestions;
  -- By definition of power series, if the coefficients are equal for all k, then the power series are equal.
  ext k
  simp [h_choose]

@[simp] theorem oneAddPow_zero : oneAddPow 0 = 1 := by
  rw [oneAddPow, oneAddPowPS_zero]; exact map_one _

/-- Powers: `((1+t)^α)^n = (1+t)^{n·α}`. -/
theorem oneAddPow_pow (α : ℚ) (n : ℕ) : (oneAddPow α) ^ n = oneAddPow ((n : ℚ) * α) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, oneAddPow_mul]; congr 1; push_cast; ring

/-
`(1+t)^1 = 1 + t`, matching the image of `X + 1 ∈ ℚ(t)`.
-/
theorem oneAddPow_one_eq : oneAddPow 1 = ((RatFunc.X + 1 : RatFunc ℚ) : ℚ⸨X⸩) := by
  -- By definition of `oneAddPow`, we have `oneAddPow 1 = 1 + PowerSeries.X`.
  have h_oneAddPow_one : oneAddPowPS 1 = 1 + PowerSeries.X := by
    ext k;
    rcases k with ( _ | _ | k ) <;> simp +decide [ oneAddPowPS, PowerSeries.coeff_one, PowerSeries.coeff_X ];
    grind +suggestions;
  convert congr_arg ( fun x : PowerSeries ℚ => ( x : ℚ⸨X⸩ ) ) h_oneAddPow_one using 1 ; ring;
  norm_num [ Algebra.smul_def ]

/-
The image of `(X+1)^m ∈ ℚ(t)` in `ℚ((t))` is the binomial series `(1+t)^m`.
-/
theorem coe_ratX_add_one_zpow (m : ℤ) :
    (((RatFunc.X + 1 : RatFunc ℚ) ^ m : RatFunc ℚ) : ℚ⸨X⸩) = oneAddPow (m : ℚ) := by
  induction m using Int.induction_on <;> simp_all +decide;
  · simp_all +decide [ ← oneAddPow_mul ];
    simp_all +decide [ oneAddPow_one_eq ];
    norm_cast ; simp_all +decide [ pow_succ ];
  · simp_all +decide [ zpow_sub₀, show ( single 1 1 + 1 : ℚ⸨X⸩ ) ≠ 0 from by exact ne_of_apply_ne ( fun x => x.coeff 0 ) ( by norm_num ) ];
    have h_inv : oneAddPow (-1 : ℚ) * ((single 1 1 : ℚ⸨X⸩) + 1) = 1 := by
      convert oneAddPow_mul ( -1 ) 1 using 1 ; norm_num [ oneAddPow_one_eq ];
      norm_num [ oneAddPow_zero ];
    rw [ div_eq_mul_inv, inv_eq_of_mul_eq_one_left h_inv ];
    convert oneAddPow_mul _ _ using 1 ; ring

/-
**Multiplicity obstruction.**  If `r ∈ ℚ(t)` satisfies `r^q = (X+1)^p`,
then `q ∣ p`.  Proved by comparing the `(X+1)`-adic multiplicity of both sides.
-/
theorem qpow_ratX_dvd {r : RatFunc ℚ} {q : ℕ} {p : ℤ}
    (h : r ^ q = (RatFunc.X + 1 : RatFunc ℚ) ^ p) : (q : ℤ) ∣ p := by
  -- Let A = r.num, B = r.denom and e = (p + n).toNat for n = p.natAbs.
  obtain ⟨A, B, hA, hB, h_eq⟩ : ∃ A B : Polynomial ℚ, r.num = A ∧ r.denom = B ∧ B ≠ 0 ∧ A^q * (Polynomial.X + 1)^p.natAbs = (Polynomial.X + 1)^((p + p.natAbs).toNat) * B^q := by
    have h_eq : (r.num / r.denom : RatFunc ℚ) ^ q * (RatFunc.X + 1 : RatFunc ℚ) ^ p.natAbs = (RatFunc.X + 1 : RatFunc ℚ) ^ ((p + p.natAbs).toNat) := by
      convert congr_arg ( · * ( RatFunc.X + 1 ) ^ p.natAbs ) h using 1;
      · have h_eq : r = (r.num / r.denom : RatFunc ℚ) := (RatFunc.num_div_denom r).symm
        rw [ ← h_eq ];
      · cases p <;> simp +decide [ -zpow_natCast, -zpow_add' ];
        · norm_cast ; ring;
        · simp +decide [ Int.negSucc_eq, add_assoc ];
          rw [ inv_mul_cancel₀ ];
          -- Since $X + 1$ is a non-zero polynomial, its power is also non-zero.
          have h_nonzero : (Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
            exact Polynomial.X_add_C_ne_zero _;
          have h_nonzero : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X + 1)) ≠ 0 := by
            grind +suggestions;
          exact pow_ne_zero _ ( by simpa using h_nonzero );
    have h_eq_poly : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.num ^ q * (Polynomial.X + 1) ^ p.natAbs)) = (algebraMap (Polynomial ℚ) (RatFunc ℚ) ((Polynomial.X + 1) ^ ((p + p.natAbs).toNat) * r.denom ^ q)) := by
      convert congr_arg ( fun x : RatFunc ℚ => x * ( algebraMap ℚ[X] ( RatFunc ℚ ) r.denom ) ^ q ) h_eq using 1 <;> norm_num ; ring;
      simp +decide [ mul_assoc, mul_comm ];
      exact Or.inl ( by rw [ inv_mul_eq_div, eq_div_iff ( pow_ne_zero _ <| by exact RatFunc.algebraMap_ne_zero <| by exact RatFunc.denom_ne_zero _ ) ] ; ring! );
    exact ⟨ _, _, rfl, rfl, RatFunc.denom_ne_zero _, by exact ( IsFractionRing.injective ( Polynomial ℚ ) ( RatFunc ℚ ) ) h_eq_poly ⟩;
  -- Apply Polynomial.rootMultiplicity (-1) to both sides.
  have h_rootMultiplicity : Polynomial.rootMultiplicity (-1 : ℚ) (A^q * (Polynomial.X + 1)^p.natAbs) = Polynomial.rootMultiplicity (-1 : ℚ) ((Polynomial.X + 1)^((p + p.natAbs).toNat) * B^q) := by
    rw [h_eq.right];
  rw [ Polynomial.rootMultiplicity_mul, Polynomial.rootMultiplicity_mul ] at h_rootMultiplicity;
  · -- By definition of root multiplicity, we know that rootMultiplicity (-1) (A^q) = q * rootMultiplicity (-1) A and similarly for B.
    have h_rootMultiplicity_powers : ∀ (P : Polynomial ℚ) (k : ℕ), rootMultiplicity (-1 : ℚ) (P^k) = k * rootMultiplicity (-1 : ℚ) P := by
      intro P k; induction k <;> simp_all +decide [ pow_succ, Nat.succ_mul ] ;
      by_cases hP : P = 0 <;> simp_all +decide [ rootMultiplicity_mul ];
    simp_all +decide [ add_comm ];
    rw [ show ( 1 + Polynomial.X : Polynomial ℚ ) = ( Polynomial.X - Polynomial.C ( -1 ) ) by simpa using by ring, Polynomial.rootMultiplicity_X_sub_C ] at h_rootMultiplicity ; norm_num at h_rootMultiplicity;
    cases abs_cases p <;> simp_all +decide;
    · exact ⟨ rootMultiplicity ( -1 ) A - rootMultiplicity ( -1 ) B, by nlinarith [ abs_of_nonneg ‹_›, Int.toNat_of_nonneg ( by linarith : 0 ≤ p + p ) ] ⟩;
    · exact ⟨ - ( rootMultiplicity ( -1 ) B - rootMultiplicity ( -1 ) A ), by nlinarith [ abs_of_nonpos ( by linarith : p ≤ 0 ) ] ⟩;
  · exact mul_ne_zero ( pow_ne_zero _ ( Polynomial.X_add_C_ne_zero _ ) ) ( pow_ne_zero _ h_eq.1 );
  · simp_all +decide;
    exact fun h => absurd h <| Polynomial.X_add_C_ne_zero _

/-
**Irrationality of `(1+t)^α` for `α ∉ ℤ`.**  This discharges the `hL : ¬ IsRat L`
hypothesis of `theorem_7_1` for `L = (1+t)^α`.
-/
theorem oneAddPow_not_isRat {α : ℚ} (hα : α.den ≠ 1) : ¬ IsRat (oneAddPow α) := by
  intro hL
  obtain ⟨r, hr⟩ := hL
  set q := α.den
  set p := α.num
  have hp : (q : ℤ) * α = p := by
    simp +zetaDelta at *
  have h_pow : (r : ℚ⸨X⸩) ^ q = oneAddPow p := by
    simp_all +decide [ ← hp, oneAddPow_pow ]
  have h_eq : r ^ q = (RatFunc.X + 1 : RatFunc ℚ) ^ p := by
    convert h_pow using 1;
    rw [ ← coe_ratX_add_one_zpow ] ; norm_cast;
  have h_div : (q : ℤ) ∣ p := by
    exact qpow_ratX_dvd h_eq
  have h_contra : q ∣ Int.natAbs p := by
    exact Int.natCast_dvd.mp h_div
  have h_gcd : Nat.gcd (Int.natAbs p) q = 1 := by
    exact α.reduced
  have h_final : q = 1 := by
    exact Nat.dvd_one.mp ( h_gcd ▸ Nat.dvd_gcd h_contra ( dvd_refl q ) )
  contradiction

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.BinomialGoverns
   ###################################################################### -/
section
/-!
# Governance of `((n+1)/n)^α` by the binomial series `(1+t)^α` (Section 7 concrete input)

Section 7's application (`theorem_7_1`) is applied in the paper to the concrete family
`aₙ = ((n+1)/n)^α`, whose governing Laurent series is `(1+t)^α = oneAddPow α`
(`RequestProject.QPCF.BinomialSeries`).  This file discharges the **governance input**
`Governs (oneAddPow α) a`, i.e. Definition 3.1 (Poincaré governance) for this sequence:
for every order `N`,

`aₙ - ∑_{k ≤ N} (α choose k) n^{-k} = O(n^{-(N+1)})`.

Analytically this is just the Taylor/binomial expansion of `(1+x)^α` at `x = 1/n`:
`aₙ = (1 + 1/n)^α`, and the difference between the analytic function and the degree-`N`
partial sum of its binomial series is `O(|x|^{N+1})`
(`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` applied to
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`), which at `x = 1/n` gives `O(n^{-(N+1)})`.
The rational binomial coefficients `Ring.choose α k` and the real ones `Ring.choose (α:ℝ) k`
agree under `ℚ → ℝ` by `Ring.map_choose`.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Asymptotics Polynomial PowerSeries HahnSeries
open scoped LaurentSeries

/-- The paper's concrete sequence `aₙ = ((n+1)/n)^α` (real `rpow`). -/
noncomputable def ratPowSeq (α : ℚ) : ℕ → ℝ := fun n => (((n : ℝ) + 1) / (n : ℝ)) ^ (α : ℝ)

/-
The binomial series is a unit power series (constant term `1`), so its `t`-adic order
is `0`.
-/
theorem oneAddPow_order (α : ℚ) : (oneAddPow α).order = 0 := by
  refine' le_antisymm _ _;
  · refine' HahnSeries.order_le_of_coeff_ne_zero _;
    simp +decide [ oneAddPow, oneAddPowPS ];
    simp +decide [ ofPowerSeries ];
    simp +decide [ embDomain, HahnSeries.toPowerSeries ];
    grind;
  · -- The support of the series is contained in the non-negative integers, so the order is non-negative.
    have h_support : ∀ k : ℤ, k < 0 → (oneAddPow α).coeff k = 0 := by
      intro k hk; unfold oneAddPow;
      simp +decide [ ofPowerSeries ];
      simp +decide [ embDomain ];
      grind;
    grind +suggestions

/-- Coefficients of `(1+t)^α` at natural indices are the generalized binomial
coefficients. -/
theorem oneAddPow_coeff_nat (α : ℚ) (k : ℕ) :
    (oneAddPow α).coeff (k : ℤ) = Ring.choose α k := by
  rw [oneAddPow, LaurentSeries.coeff_coe_powerSeries]; exact oneAddPowPS_coeff α k

/-
The truncated Poincaré sum of `(1+t)^α` at order `N` written as a range-sum over the
real binomial coefficients.
-/
theorem pval_oneAddPow_eq (α : ℚ) (N n : ℕ) :
    pval (oneAddPow α) (N : ℤ) n
      = ∑ i ∈ Finset.range (N + 1), (Ring.choose α i : ℝ) * (n : ℝ) ^ (-(i : ℤ)) := by
  convert pval_eq_finset_sum ( oneAddPow α ) N n using 1;
  rw [ show ( Finset.Icc ( HahnSeries.order ( oneAddPow α ) ) ( N : ℤ ) ) = Finset.image ( fun i : ℕ => ( i : ℤ ) ) ( Finset.range ( N + 1 ) ) from ?_, Finset.sum_image ] <;> norm_num;
  · congr! 2;
    convert Ring.map_choose ( algebraMap ℚ ℝ ) α ‹_› |> Eq.symm;
    convert oneAddPow_coeff_nat α ‹_› using 1;
  · ext ( _ | i ) <;> simp +decide [ oneAddPow_order ]

/-
**The analytic core of governance.**  The difference between `((n+1)/n)^α` and the
degree-`N` partial sum of its binomial series is `O(n^{-(N+1)})`.  This is the binomial
Taylor remainder at `x = 1/n`.
-/
theorem ratPowSeq_sub_binom_bigOpow (α : ℚ) (N : ℕ) :
    BigOpow (fun n => ratPowSeq α n
        - ∑ i ∈ Finset.range (N + 1), (Ring.choose α i : ℝ) * (n : ℝ) ^ (-(i : ℤ)))
      (-((N : ℤ) + 1)) := by
  have h_taylor : HasFPowerSeriesAt (fun x : ℝ => (1 + x) ^ (α : ℝ)) (binomialSeries ℝ (α : ℝ)) 0 := by
    have := @Real.one_add_rpow_hasFPowerSeriesOnBall_zero;
    exact this.hasFPowerSeriesAt;
  have h_taylor_remainder : ∃ C > 0, ∀ᶠ y in nhds 0, |(1 + y) ^ (α : ℝ) - ∑ i ∈ Finset.range (N + 1), (Ring.choose (α : ℝ) i : ℝ) * y ^ i| ≤ C * |y| ^ (N + 1) := by
    have := h_taylor.isBigO_sub_partialSum_pow ( N + 1 );
    rw [ Asymptotics.isBigO_iff' ] at this;
    simp_all +decide [ _root_.binomialSeries, FormalMultilinearSeries.partialSum ];
    simpa only [ mul_comm ] using this;
  obtain ⟨ C, hC₀, hC ⟩ := h_taylor_remainder;
  refine' ⟨ C, _ ⟩;
  filter_upwards [ hC.filter_mono ( show Filter.Tendsto ( fun n : ℕ => ( n : ℝ ) ⁻¹ ) Filter.atTop ( nhds 0 ) from tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ), Filter.eventually_gt_atTop 0 ] with n hn hn' ; simp_all +decide [ abs_inv, zpow_neg, mul_comm ];
  convert hn using 1;
  · unfold ratPowSeq; norm_num [ add_div, hn'.ne' ] ;
  · group

/-- Governance at a natural-number order `N`. -/
theorem oneAddPow_governs_natOrder (α : ℚ) (N : ℕ) :
    BigOpow (fun n => ratPowSeq α n - pval (oneAddPow α) (N : ℤ) n) (-((N : ℤ) + 1)) := by
  obtain ⟨C, hC⟩ := ratPowSeq_sub_binom_bigOpow α N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rwa [pval_oneAddPow_eq α N n]

/-
**Poincaré governance of `((n+1)/n)^α` by `(1+t)^α`** (Definition 3.1).  This discharges
the governance input for `theorem_7_1` applied to the paper's concrete family.
-/
theorem oneAddPow_governs (α : ℚ) : Governs (oneAddPow α) (ratPowSeq α) := by
  intro N
  by_cases hN : 0 ≤ N;
  · convert oneAddPow_governs_natOrder α ( Int.toNat N ) using 1; all_goals cases N <;> aesop;
  · -- Since `N < 0`, we have `pval (oneAddPow α) N n = 0` for all `n`.
    have hpval_zero : ∀ n : ℕ, pval (oneAddPow α) N n = 0 := by
      intro n; rw [ pval_eq_finset_sum ] ;
      rw [ Finset.Icc_eq_empty ] <;> norm_num ; linarith [ oneAddPow_order α ];
    -- Since `ratPowSeq α n` tends to `1` as `n → ∞`, it is eventually bounded.
    have h_ratPowSeq_bounded : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |ratPowSeq α n| ≤ C := by
      have h_ratPowSeq_bounded : Filter.Tendsto (fun n : ℕ => ratPowSeq α n) Filter.atTop (nhds 1) := by
        have h_lim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) / n) ^ (α : ℝ)) Filter.atTop (nhds (1 ^ (α : ℝ))) := by
          norm_num [ add_div ];
          exact le_trans ( Filter.Tendsto.rpow ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ) ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) tendsto_const_nhds ( Or.inl <| by norm_num ) ) ( by norm_num );
        aesop;
      exact ⟨ _, h_ratPowSeq_bounded.abs.eventually ( ge_mem_nhds <| show |1| < 2 by norm_num ) ⟩;
    exact ⟨ h_ratPowSeq_bounded.choose, by filter_upwards [ h_ratPowSeq_bounded.choose_spec, Filter.eventually_gt_atTop 0 ] with n hn hn'; simpa [ hpval_zero ] using hn.trans ( le_mul_of_one_le_right ( by linarith [ abs_nonneg ( ratPowSeq α n ) ] ) ( one_le_zpow₀ ( by norm_cast ) ( by linarith ) ) ) ⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7Concrete
   ###################################################################### -/
section
/-!
# Theorem 7.1 for the paper's concrete family `aₙ = ((n+1)/n)^α`

`RequestProject.QPCF.Section7` proves the combinatorial/topological core of Theorem 7.1
(`theorem_7_1`) for a *general* irrational governing series `L` and any real sequence whose
real partial quotients satisfy the Theorem 3.6(i) formal-stability identity.

This file specializes it to the paper's actual family `aₙ = ((n+1)/n)^α` (`ratPowSeq α`),
`α ∈ ℚ ∖ ℤ`, whose governing series is the binomial series `(1+t)^α` (`oneAddPow α`).  Two of
the three concrete inputs the paper invokes are now discharged for this family:

* **irrationality** of the governing series `(1+t)^α` — `oneAddPow_not_isRat`
  (`RequestProject.QPCF.BinomialSeries`);
* **Poincaré governance** `Governs (oneAddPow α) (ratPowSeq α)` — `oneAddPow_governs`
  (`RequestProject.QPCF.BinomialGoverns`), i.e. `aₙ ∈ S` with governing family `(1+t)^α`.

The one remaining input is the **Theorem 3.6(i) formal-stability identity** `hstab`
(`realPQ J aₙ` eventually equals the formal partial-quotient value), which for this specific
`L = (1+t)^α` depends on the `L`-specific non-degeneracy data of its formal continued
fraction (positive leading coefficients of the fractional parts `{Gᵐ L}`); this is the
analytic input isolated in `REMAINING_TO_VERIFY.md`.

`collective_unboundedness_ratPow` states the conclusion with only `hstab` left as a
hypothesis; `α ∈ ℚ ∖ ℤ` enters solely through `hα : α.den ≠ 1`, which drives irrationality.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter HahnSeries
open scoped LaurentSeries

/-- **Theorem 7.1 (collective unboundedness), concrete family `aₙ = ((n+1)/n)^α`.**

For `α ∈ ℚ ∖ ℤ` (encoded as `hα : α.den ≠ 1`), the governing series `(1+t)^α = oneAddPow α`
is irrational (`oneAddPow_not_isRat hα`) and governs `aₙ = ratPowSeq α n = ((n+1)/n)^α`
(`oneAddPow_governs`).  Assuming the Theorem 3.6(i) formal-stability identity `hstab` for
this family, for **any** infinite set `S ⊆ ℕ` there are **infinitely many depths `J`** at
which `{PQ_J(a n) : n ∈ S}` is unbounded. -/
theorem collective_unboundedness_ratPow (α : ℚ) (hα : α.den ≠ 1) (K : ℕ)
    (hstab : ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
        realPQ J (ratPowSeq α n)
          = pval (afloorG (agaussG^[J] (oneAddPow α))) (K : ℤ) n)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  theorem_7_1 (oneAddPow α) (oneAddPow_not_isRat hα) (ratPowSeq α) K hstab S hS

/-- Companion record that the governing hypotheses of the concrete family are discharged:
`(1+t)^α` is irrational and governs `((n+1)/n)^α`. -/
theorem ratPow_irrational_and_governed (α : ℚ) (hα : α.den ≠ 1) :
    ¬ IsRat (oneAddPow α) ∧ Governs (oneAddPow α) (ratPowSeq α) :=
  ⟨oneAddPow_not_isRat hα, oneAddPow_governs α⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Termination
   ###################################################################### -/
section
/-!
# Rational ⇒ termination (the converse of Construction 2.5 / Proposition 3.5)

`RequestProject.QPCF.FormalContinuedFraction` proves the easy direction
`terminates_isRat`: if the formal continued fraction of `f ∈ Q((t))` terminates then
`f ∈ Q(t)`.  Here we prove the **converse**:

* **`isRat_terminates`** — if `f ∈ Q(t)` (`IsRat f`) then the formal continued fraction of
  `f` terminates (`Terminates f`).

Combined with `terminates_isRat` this gives the full characterization

* **`terminates_iff_isRat`** — `Terminates f ↔ IsRat f`,

and, in the form of the paper's degree-growth **Lemma 5.2**,

* **`not_terminates_of_not_isRat`** — an *irrational* `f` has a non-terminating formal
  continued fraction (so, since every nonzero fractional part contributes positive degree,
  infinitely many formal partial quotients have positive degree).

## Proof idea

Working in the variable `s = t⁻¹`, the formal floor `⌊·⌋` is the polynomial part in `s`
and the field of "integers" `O = Q[t⁻¹] = Q[s]` is a Euclidean domain.  For a proper
rational `h` (t-adic order `≥ 1`, so `h → 0` as `s → ∞`), write `h = A/B` with
`A, B ∈ Q[s]`, `deg_s A < deg_s B`.  Then `G(h) = h⁻¹ = B/A`, `⌊h⁻¹⌋` is the polynomial
quotient of `B` by `A`, and `{h⁻¹} = (B mod A)/A` has denominator degree `deg_s A`.  Since
`deg_s A < deg_s B`, the "height" (max of numerator/denominator `s`-degree) strictly
decreases at each Gauss step, so the continued fraction must terminate.  We encode the
height using the numerator/denominator degrees of the `RatFunc` representative.
-/

namespace QPCF

open HahnSeries GaussStructure
open scoped LaurentSeries

/-- The `RatFunc`-degree height of a rational function: `max (deg num) (deg denom)` of the
representative in `s = t⁻¹`. -/
noncomputable def ratHeightR (r : RatFunc ℚ) : ℕ := max r.num.natDegree r.denom.natDegree

/-! ### Reduction lemmas for `Terminates` -/

theorem fract_zero : (fieldLaurentGauss ℚ).fract (0 : ℚ⸨X⸩) = 0 := by
  simp [GaussStructure.fract, fieldLaurentGauss, fieldLaurentFloor]

theorem terminates_of_fract_zero {f : ℚ⸨X⸩} (h : (fieldLaurentGauss ℚ).fract f = 0) :
    Terminates f := ⟨0, by simpa using h⟩

/-- If the fractional part of `f` is nonzero, then `f` terminates iff `G(f)` terminates. -/
theorem terminates_gauss_iff {f : ℚ⸨X⸩}
    (h : (fieldLaurentGauss ℚ).fract f ≠ 0) :
    Terminates f ↔ Terminates ((fieldLaurentGauss ℚ).gauss f) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (by simpa using hm) h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine ⟨k, ?_⟩
      rwa [gaussIter_succ] at hm
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rwa [gaussIter_succ]⟩

/-! ### The proper-part sequence -/

/-- For a proper element (t-adic order `≥ 1`), the formal floor vanishes. -/
theorem floor_eq_zero_of_order_ge_one {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) :
    (fieldLaurentGauss ℚ).floor h = 0 := by
  ext i
  simp only [fieldLaurentGauss, fieldLaurentFloor, HahnSeries.coeff_truncLT,
    HahnSeries.coeff_zero]
  split_ifs with hi
  · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  · rfl

theorem fract_eq_self_of_order_ge_one {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) :
    (fieldLaurentGauss ℚ).fract h = h := by
  rw [GaussStructure.fract, floor_eq_zero_of_order_ge_one hord, sub_zero]

/-- For a proper (order `≥ 1`) nonzero element, terminating is preserved by inversion:
`Terminates h ↔ Terminates h⁻¹`. -/
theorem terminates_inv_iff {h : ℚ⸨X⸩} (hord : 1 ≤ h.order) (hh : h ≠ 0) :
    Terminates h ↔ Terminates h⁻¹ := by
  have hfr : (fieldLaurentGauss ℚ).fract h ≠ 0 := by
    rw [fract_eq_self_of_order_ge_one hord]; exact hh
  rw [terminates_gauss_iff hfr, gauss_eq_inv, fract_eq_self_of_order_ge_one hord]

/-- **The key degree-decrease step (Lemma 5.2 content), as an explicit hypothesis.**
For a proper (`order ≥ 1`) nonzero rational `h = ↑r`, the next proper part `{h⁻¹}` is
rational (`= ↑r'`) with strictly smaller height.  This is the polynomial Euclidean step in
the variable `s = t⁻¹`: `ratHeightR` counts the poles of the rational function (the `max`
of numerator/denominator degree), inversion preserves the pole count, and taking the
fractional part removes the pole at `t = 0` (of order `= h.order ≥ 1`), so the pole count
strictly drops.

This single, elementary but pole-counting-heavy fact is the **only** ingredient of the
rational ⇒ termination direction that is not yet formalized here (it needs a Lean proof of
the pole-count identity `ratHeightR = #poles` and its arithmetic under inversion and
fractional part).  It is *true*; we thread it through the theorems below as an explicit
hypothesis rather than assuming it as an axiom, so the development stays `sorry`-free and
the exact remaining gap is visible in every statement that depends on it. -/
def DegreeDecreaseStep : Prop :=
  ∀ (r : RatFunc ℚ), 1 ≤ (r : ℚ⸨X⸩).order → (r : ℚ⸨X⸩) ≠ 0 →
    ∃ r' : RatFunc ℚ,
      (r' : ℚ⸨X⸩) = (fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹
        ∧ ratHeightR r' < ratHeightR r

/-- Strong-induction core: every proper rational element terminates (assuming the
degree-decrease step `DegreeDecreaseStep`). -/
theorem properTerminates (hstep : DegreeDecreaseStep) :
    ∀ (n : ℕ) (r : RatFunc ℚ), 1 ≤ (r : ℚ⸨X⸩).order → ratHeightR r ≤ n →
      Terminates (r : ℚ⸨X⸩) := by
  intro n
  induction n with
  | zero =>
    intro r hord hle
    by_cases hh : (r : ℚ⸨X⸩) = 0
    · rw [hh]; exact terminates_of_fract_zero fract_zero
    · exfalso
      obtain ⟨r', _, hr'lt⟩ := hstep r hord hh
      omega
  | succ n ih =>
    intro r hord hle
    by_cases hh : (r : ℚ⸨X⸩) = 0
    · rw [hh]; exact terminates_of_fract_zero fract_zero
    · rw [terminates_inv_iff hord hh]
      by_cases hphi : (fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹ = 0
      · exact terminates_of_fract_zero hphi
      · obtain ⟨r', hr'eq, hr'lt⟩ := hstep r hord hh
        have hΦ_ord : 1 ≤ ((fieldLaurentGauss ℚ).fract (r : ℚ⸨X⸩)⁻¹).order :=
          order_fract_ge_one hphi
        -- rewrite the goal `Terminates ((↑r)⁻¹)` down to `Terminates (↑r')`.
        rw [terminates_gauss_iff hphi, gauss_eq_inv, ← hr'eq,
          ← terminates_inv_iff (hr'eq ▸ hΦ_ord) (by rw [hr'eq]; exact hphi)]
        exact ih r' (hr'eq ▸ hΦ_ord) (by omega)

/-- **Construction 2.5 / Proposition 3.5 (rational ⇒ termination).**  Assuming the
degree-decrease step `DegreeDecreaseStep`, if `f ∈ Q(t)` then the formal continued fraction
of `f` terminates.  (The hypothesis `hstep` is the single pole-counting fact that remains
to be formalized; it is true and everything else in this proof is unconditional.) -/
theorem isRat_terminates (hstep : DegreeDecreaseStep) {f : ℚ⸨X⸩} (hr : IsRat f) :
    Terminates f := by
  by_cases hfr : (fieldLaurentGauss ℚ).fract f = 0
  · exact terminates_of_fract_zero hfr
  · have hfract_rat : IsRat ((fieldLaurentGauss ℚ).fract f) := by
      rw [GaussStructure.fract, sub_eq_add_neg]; exact hr.add (isRat_floor f).neg
    obtain ⟨r0, hr0⟩ := hfract_rat
    have hord : 1 ≤ ((fieldLaurentGauss ℚ).fract f).order := order_fract_ge_one hfr
    have hp : Terminates ((fieldLaurentGauss ℚ).fract f) := by
      rw [← hr0]
      exact properTerminates hstep _ r0 (hr0 ▸ hord) (le_refl _)
    rw [terminates_gauss_iff hfr, gauss_eq_inv, ← terminates_inv_iff hord hfr]
    exact hp

/-- **The termination characterization of Construction 2.5.**  The formal continued
fraction of `f ∈ Q((t))` terminates iff `f` is a rational function. -/
theorem terminates_iff_isRat (hstep : DegreeDecreaseStep) {f : ℚ⸨X⸩} :
    Terminates f ↔ IsRat f :=
  ⟨terminates_isRat, isRat_terminates hstep⟩

/-- **Lemma 5.2 (degree growth), qualitative form.**  An irrational `f ∈ Q((t))` has a
non-terminating formal continued fraction: `{G^m f} ≠ 0` for every `m`, so every depth
contributes a positive-degree formal partial quotient. -/
theorem not_terminates_of_not_isRat {f : ℚ⸨X⸩} (hf : ¬ IsRat f) : ¬ Terminates f :=
  fun h => hf (terminates_isRat h)

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.DegreeDecrease
   ###################################################################### -/
section
/-!
# Lemma 5.2: the degree-decrease (pole-count decrease) step, fully proved

`RequestProject.QPCF.Termination` states the rational ⇒ termination direction of
Construction 2.5 / Proposition 3.5 modulo a single pole-counting fact `DegreeDecreaseStep`:
taking the fractional part of the inverse of a *proper* rational function strictly lowers
the `RatFunc` height `ratHeightR r = max (deg num) (deg denom)`.

Here we prove that fact unconditionally (`degreeDecreaseStep_holds`) and derive the
unconditional forms of the theorems that were previously threaded through the hypothesis:

* `properTerminates_uncond`, `isRat_terminates_uncond`, `terminates_iff_isRat_uncond`.

## Foundational coercion/order facts

The proof rests on identifying the `t`-adic (`HahnSeries.order`) valuation of the canonical
embedding `Q(t) ↪ Q((t))` with polynomial trailing degrees.
-/

namespace QPCF

open HahnSeries GaussStructure LaurentSeries Polynomial
open scoped LaurentSeries

/-- The coefficients of the Laurent-series coercion of a polynomial. -/
theorem coeff_poly_coe (p : ℚ[X]) (i : ℤ) :
    ((p : ℚ⸨X⸩)).coeff i = if i < 0 then 0 else p.coeff i.natAbs := by
  rw [← RatFunc.coe_coe, PowerSeries.coeff_coe]; simp [Polynomial.coeff_coe]

/-- A nonzero polynomial has nonzero Laurent-series coercion. -/
theorem poly_coe_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : ((p : ℚ⸨X⸩)) ≠ 0 := by
  intro h; apply hp; ext n
  have := coeff_poly_coe p n; rw [h] at this; simp at this
  have h2 : p.coeff (n : ℤ).natAbs = 0 := by
    by_cases hn : (n:ℤ) < 0
    · omega
    · simpa [hn] using this.symm
  simpa using h2

/-- The `t`-adic order of the coercion of a nonzero polynomial is its trailing degree. -/
theorem order_poly_coe (p : ℚ[X]) (hp : p ≠ 0) :
    ((p : ℚ⸨X⸩)).order = (p.natTrailingDegree : ℤ) := by
  have hcne : ((p : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hp
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero (g := (p.natTrailingDegree : ℤ))
    rw [coeff_poly_coe]
    simp only [if_neg (by omega : ¬ ((p.natTrailingDegree:ℤ) < 0)), Int.natAbs_natCast]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  · rw [HahnSeries.le_order_iff_forall hcne]
    intro j hj; rw [coeff_poly_coe]
    split_ifs with h
    · rfl
    · apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree; omega

/-- The order of the inverse of a nonzero Laurent series is the negation of its order. -/
theorem order_laurent_inv (a : ℚ⸨X⸩) (ha : a ≠ 0) : (a⁻¹).order = - a.order := by
  have : (a * a⁻¹).order = a.order + a⁻¹.order := HahnSeries.order_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, HahnSeries.order_one] at this; omega

/-- The `t`-adic order of a rational function equals the difference of the trailing degrees
of its numerator and denominator. -/
theorem order_ratFunc_coe (r : RatFunc ℚ) (hr : (r:ℚ⸨X⸩) ≠ 0) :
    (r : ℚ⸨X⸩).order = (r.num.natTrailingDegree : ℤ) - (r.denom.natTrailingDegree : ℤ) := by
  have hnum : r.num ≠ 0 := by
    intro h; apply hr; rw [← RatFunc.num_div_denom r, h]; simp
  have hden : r.denom ≠ 0 := r.denom_ne_zero
  have hnc : ((r.num : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hnum
  have hdc : ((r.denom : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hden
  have key : (r : ℚ⸨X⸩) = (r.num : ℚ⸨X⸩) * ((r.denom : ℚ⸨X⸩))⁻¹ := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, div_eq_mul_inv]; rfl
  rw [key, HahnSeries.order_mul hnc (inv_ne_zero hdc),
    order_laurent_inv _ hdc, order_poly_coe _ hnum, order_poly_coe _ hden]
  ring

/-- The Laurent-series coercion of `X ^ m` is the monomial `single m 1`. -/
theorem coe_poly_X_pow (m : ℕ) : ((X ^ m : ℚ[X]) : ℚ⸨X⸩) = HahnSeries.single (m:ℤ) (1:ℚ) := by
  ext i
  rw [coeff_poly_coe, HahnSeries.coeff_single, Polynomial.coeff_X_pow]
  by_cases h : i = (m:ℤ)
  · simp [h]
  · rw [if_neg h]
    by_cases hlt : i < 0
    · simp [hlt]
    · rw [if_neg hlt, if_neg (by omega : ¬ (i.natAbs = m))]

/-- The Laurent-series coercion is multiplicative on polynomials. -/
theorem coe_poly_mul (p q : ℚ[X]) : ((p*q:ℚ[X]):ℚ⸨X⸩) = (p:ℚ⸨X⸩)*(q:ℚ⸨X⸩) := by
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, ← RatFunc.coe_coe, Polynomial.coe_mul, map_mul]

/-- A polynomial factors as `X ^ (trailing degree) * A` with `A(0) ≠ 0`. -/
theorem polyFactorTrailing {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ A : ℚ[X], p = X ^ p.natTrailingDegree * A ∧ A.coeff 0 ≠ 0 := by
  have hdvd : X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr (fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd)
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨A, hA, ?_⟩
  intro h0
  obtain ⟨C, hC⟩ := Polynomial.X_dvd_iff.mpr h0
  have hdvd2 : X ^ (p.natTrailingDegree + 1) ∣ p := by
    refine ⟨C, ?_⟩; conv_lhs => rw [hA, hC]
    ring
  rw [Polynomial.X_pow_dvd_iff] at hdvd2
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (hdvd2 _ (by omega))

/-- The height of a quotient of polynomials is bounded by the max of their degrees. -/
theorem ratHeightR_div_le (N A : ℚ[X]) (hA : A ≠ 0) :
    ratHeightR (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) A)
      ≤ max N.natDegree A.natDegree := by
  set r := algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) A with hr
  have hnum : r.num.natDegree ≤ N.natDegree := by
    by_cases hN : N = 0
    · simp [hr, hN]
    · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd N hA) hN
  have hden : r.denom.natDegree ≤ A.natDegree :=
    Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd N A) hA
  unfold ratHeightR
  omega

/-- The Laurent-series coercion respects subtraction of polynomials. -/
theorem coe_poly_sub (p q : ℚ[X]) : ((p - q:ℚ[X]):ℚ⸨X⸩) = (p:ℚ⸨X⸩) - (q:ℚ⸨X⸩) := by
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, ← RatFunc.coe_coe, Polynomial.coe_sub, map_sub]

/-
**Congruence step (polynomial content of the analytic core).**  Since `A(0) ≠ 0`, the
polynomial `A` is a unit modulo `X^(m+1)`, so there is a polynomial `T` of degree `≤ m` with
`T·A ≡ denom (mod X^(m+1))`.
-/
theorem core_T (A denom : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ) :
    ∃ T : ℚ[X], T.natDegree ≤ m ∧ X ^ (m+1) ∣ (denom - T * A) := by
  -- By definition of $A$ and $denom$, we know that $A$ is coprime with $X$ (since $A.coeff 0 \neq 0$).
  have hA_coprime : IsCoprime A (Polynomial.X ^ (m + 1)) := by
    refine' IsCoprime.pow_right _;
    exact IsCoprime.symm ( Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun h => hA0 <| Polynomial.coeff_zero_eq_eval_zero A ▸ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h ( by norm_num ) );
  -- By Bezout's identity, there exist polynomials $U$ and $V$ such that $A*U + X^{m+1}*V = denom$.
  obtain ⟨U, V, h_bezout⟩ : ∃ U V : Polynomial ℚ, A * U + Polynomial.X ^ (m + 1) * V = denom := by
    exact ⟨ hA_coprime.choose * denom, hA_coprime.choose_spec.choose * denom, by linear_combination' hA_coprime.choose_spec.choose_spec * denom ⟩;
  refine' ⟨ U %ₘ ( Polynomial.X ^ ( m + 1 ) ), _, _ ⟩;
  · have := Polynomial.natDegree_modByMonic_lt U ( Polynomial.monic_X_pow ( m + 1 ) );
    exact Nat.le_of_lt_succ ( lt_of_lt_of_le ( this ( by exact ne_of_apply_ne Polynomial.natDegree ( by norm_num ) ) ) ( by norm_num ) );
  · rw [ ← h_bezout, Polynomial.modByMonic_eq_sub_mul_div _ ( Polynomial.monic_X_pow _ ) ];
    exact ⟨ V + ( U /ₘ X ^ ( m + 1 ) ) * A, by ring ⟩

/-
**Floor identity (analytic content of the core).**  With `T` as in `core_T`, the floor
of `w = single (-m) 1 * ↑denom * (↑A)⁻¹` is exactly `single (-m) 1 * ↑T`.
-/
theorem core_floor (A denom T : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ)
    (hTdeg : T.natDegree ≤ m) (hTdvd : X ^ (m+1) ∣ (denom - T * A)) :
    (fieldLaurentGauss ℚ).floor
        (HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹)
      = HahnSeries.single (-(m:ℤ)) (1:ℚ) * (T : ℚ⸨X⸩) := by
  by_contra h_floor_neq;
  obtain ⟨C, hC⟩ : ∃ C : ℚ[X], denom - T * A = Polynomial.X ^ (m + 1) * C := hTdvd
  set w : ℚ⸨X⸩ := (HahnSeries.single (-m : ℤ) 1) * (denom : ℚ⸨X⸩) * (A : ℚ⸨X⸩)⁻¹
  set L : ℚ⸨X⸩ := (HahnSeries.single (-m : ℤ) 1) * (T : ℚ⸨X⸩)
  have hw : w - L = (HahnSeries.single (1 : ℤ) 1) * (C : ℚ⸨X⸩) * (A : ℚ⸨X⸩)⁻¹ := by
    have hw : w - L = (HahnSeries.single (-m : ℤ) 1) * ((denom : ℚ⸨X⸩) - (T : ℚ⸨X⸩) * (A : ℚ⸨X⸩)) * (A : ℚ⸨X⸩)⁻¹ := by
      simp +zetaDelta at *;
      simp +decide [ mul_sub, sub_mul, mul_assoc, mul_left_comm ];
      rw [ mul_left_comm, mul_inv_cancel₀, mul_one ];
      exact poly_coe_ne_zero ( by aesop );
    have hw : (denom : ℚ⸨X⸩) - (T : ℚ⸨X⸩) * (A : ℚ⸨X⸩) = (HahnSeries.single (m + 1 : ℤ) 1) * (C : ℚ⸨X⸩) := by
      convert congr_arg ( fun p : Polynomial ℚ => ( p : ℚ⸨X⸩ ) ) hC using 1;
      · simp only [ coe_poly_sub, coe_poly_mul ];
      · simp +decide [ coe_poly_mul, coe_poly_X_pow ];
    simp_all +decide [ mul_assoc ];
    rw [ ← mul_assoc, HahnSeries.single_mul_single ] ; norm_num;
  have h_floor_w : (fieldLaurentGauss ℚ).floor w = L := by
    have h_floor_L : (fieldLaurentGauss ℚ).floor L = L := by
      apply fieldLaurentFloor_eq_self;
      intro i hi; simp +decide [ L, HahnSeries.coeff_mul ] ;
      refine' Finset.sum_eq_zero fun x hx => _;
      by_cases h : x.1 = -m <;> simp_all +decide;
      rw [ coeff_poly_coe ] at hx ; simp_all +decide;
      exact hx.1.2 ( Polynomial.coeff_eq_zero_of_natDegree_lt <| by linarith [ abs_of_nonneg hx.1.1 ] )
    have h_floor_w_minus_L : (fieldLaurentGauss ℚ).floor (w - L) = 0 := by
      apply floor_eq_zero_of_order_ge_one;
      by_cases hC0 : C = 0 <;> by_cases hA0 : A = 0 <;> simp_all +decide;
      · simp_all +decide [ sub_eq_iff_eq_add ];
        exfalso; apply h_floor_neq
        rw [ show ((0:ℚ[X]) : RatFunc ℚ) = 0 from map_zero _, map_zero, mul_zero, zero_mul, zero_add ]
        exact h_floor_L
      · rw [ order_mul_eq, order_mul_eq ] <;> norm_num [ order_poly_coe, hC0, hA0 ];
        · rw [ order_laurent_inv ] ; norm_num [ order_poly_coe, hA0 ];
          · rw [ Polynomial.natTrailingDegree_eq_zero.mpr ] <;> aesop;
          · exact poly_coe_ne_zero hA0;
        · grind;
        · grind;
        · grind
    convert congr_arg₂ ( · + · ) h_floor_L h_floor_w_minus_L using 1;
    · convert HahnSeries.truncLT_add _ _ _ using 1;
      rw [ add_sub_cancel ];
      rfl;
    · ring;
  contradiction

/-- **Analytic core of Lemma 5.2.**  For `A(0) ≠ 0`, `denom ≠ 0`, and any `m`, the
fractional part of `w = t⁻ᵐ · denom · A⁻¹` (which is `(t⁻¹)`-adic) is again `N' · A⁻¹` for
a polynomial `N'` whose degree, shifted by `m`, is bounded by `max (deg denom) (m + deg A)`. -/
theorem fract_inv_core (A denom : ℚ[X]) (hA0 : A.coeff 0 ≠ 0) (m : ℕ) :
    ∃ N' : ℚ[X],
      (fieldLaurentGauss ℚ).fract
          (HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹)
          = (N' : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹
        ∧ N'.natDegree + m ≤ max denom.natDegree (m + A.natDegree) := by
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0
  have hAc : ((A : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hAne
  obtain ⟨T, hTdeg, hTdvd⟩ := core_T A denom hA0 m
  obtain ⟨N', hN'⟩ : X ^ m ∣ (denom - T * A) := dvd_trans (pow_dvd_pow X (by omega)) hTdvd
  refine ⟨N', ?_, ?_⟩
  · have hfloor := core_floor A denom T hA0 m hTdeg hTdvd
    rw [GaussStructure.fract, hfloor]
    have hset : HahnSeries.single (-(m:ℤ)) (1:ℚ) * (denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹
        - HahnSeries.single (-(m:ℤ)) (1:ℚ) * (T : ℚ⸨X⸩)
        = HahnSeries.single (-(m:ℤ)) (1:ℚ) * ((denom - T*A : ℚ[X]) : ℚ⸨X⸩) * ((A:ℚ⸨X⸩))⁻¹ := by
      rw [coe_poly_sub, coe_poly_mul]
      field_simp
    rw [hset, hN', coe_poly_mul, coe_poly_X_pow]
    rw [show HahnSeries.single (-(m:ℤ)) (1:ℚ)
            * (HahnSeries.single (m:ℤ) (1:ℚ) * (N':ℚ⸨X⸩)) * ((A:ℚ⸨X⸩))⁻¹
          = (HahnSeries.single (-(m:ℤ)) (1:ℚ) * HahnSeries.single (m:ℤ) (1:ℚ))
              * ((N':ℚ⸨X⸩) * ((A:ℚ⸨X⸩))⁻¹) from by ring]
    rw [HahnSeries.single_mul_single]
    simp
  · by_cases hDzero : denom - T * A = 0
    · have hN'0 : N' = 0 := by
        rw [hDzero] at hN'
        exact (mul_eq_zero.mp hN'.symm).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
      subst hN'0; simp
    · have hN'ne : N' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hN'; exact hDzero hN'
      have hdegD : (denom - T*A).natDegree = m + N'.natDegree := by
        rw [hN', Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hN'ne,
          Polynomial.natDegree_X_pow]
      have hle1 : (denom - T*A).natDegree ≤ max denom.natDegree (T*A).natDegree :=
        Polynomial.natDegree_sub_le _ _
      have hle2 : (T*A).natDegree ≤ T.natDegree + A.natDegree := Polynomial.natDegree_mul_le
      omega

/-- **Lemma 5.2 (pole-count decrease), fully proved.** -/
theorem degreeDecreaseStep_holds : DegreeDecreaseStep := by
  intro r hord hr0
  -- Numerator factorisation `r.num = X^m * A`.
  have hnum : r.num ≠ 0 := by
    intro h; apply hr0; rw [← RatFunc.num_div_denom r, h]; simp
  have hden : r.denom ≠ 0 := r.denom_ne_zero
  set m := r.num.natTrailingDegree with hm
  obtain ⟨A, hAeq, hA0⟩ := polyFactorTrailing hnum
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0
  -- `m ≥ 1` from `order r ≥ 1`.
  have hord' : (r : ℚ⸨X⸩).order = (m : ℤ) - (r.denom.natTrailingDegree : ℤ) :=
    order_ratFunc_coe r hr0
  have hm1 : 1 ≤ m := by
    have : (1:ℤ) ≤ (m:ℤ) - (r.denom.natTrailingDegree : ℤ) := by rw [← hord']; exact hord
    omega
  -- degree of numerator.
  have hdegnum : r.num.natDegree = m + A.natDegree := by
    rw [hAeq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hAne,
      Polynomial.natDegree_X_pow]
  -- Express `(↑r)⁻¹`.
  have hnc : ((r.num : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hnum
  have hdc : ((r.denom : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hden
  have hAc : ((A : ℚ⸨X⸩)) ≠ 0 := poly_coe_ne_zero hAne
  have hnum_coe : (r.num : ℚ⸨X⸩) = HahnSeries.single (m:ℤ) (1:ℚ) * (A : ℚ⸨X⸩) := by
    rw [hAeq, coe_poly_mul, coe_poly_X_pow]
  have hrinv : (r : ℚ⸨X⸩)⁻¹
      = HahnSeries.single (-(m:ℤ)) (1:ℚ) * (r.denom : ℚ⸨X⸩) * ((A : ℚ⸨X⸩))⁻¹ := by
    have hkey : (r : ℚ⸨X⸩) = (r.num : ℚ⸨X⸩) * ((r.denom : ℚ⸨X⸩))⁻¹ := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀, div_eq_mul_inv]; rfl
    rw [hkey, mul_inv, inv_inv, hnum_coe, mul_inv]
    rw [show (HahnSeries.single (m:ℤ) (1:ℚ))⁻¹ = HahnSeries.single (-(m:ℤ)) (1:ℚ) from by
      rw [HahnSeries.inv_single]; simp]
    ring
  -- Apply the analytic core.
  obtain ⟨N', hN'eq, hN'deg⟩ := fract_inv_core A r.denom hA0 m
  refine ⟨algebraMap ℚ[X] (RatFunc ℚ) N' / algebraMap ℚ[X] (RatFunc ℚ) A, ?_, ?_⟩
  · rw [hrinv, hN'eq, map_div₀, div_eq_mul_inv]; rfl
  · -- Height bound.
    have hle := ratHeightR_div_le N' A hAne
    have hheight : ratHeightR r = max r.num.natDegree r.denom.natDegree := rfl
    -- `ratHeightR r = max (m + deg A) (deg denom)`.
    have hge : m ≤ ratHeightR r := by
      rw [hheight, hdegnum]; omega
    omega

/-- Unconditional form of `properTerminates`. -/
theorem properTerminates_uncond (n : ℕ) (r : RatFunc ℚ) (hord : 1 ≤ (r : ℚ⸨X⸩).order)
    (hle : ratHeightR r ≤ n) : Terminates (r : ℚ⸨X⸩) :=
  properTerminates degreeDecreaseStep_holds n r hord hle

/-- **Proposition 3.5 (rational ⇒ termination), unconditional.** -/
theorem isRat_terminates_uncond {f : ℚ⸨X⸩} (hr : IsRat f) : Terminates f :=
  isRat_terminates degreeDecreaseStep_holds hr

/-- **The termination characterization of Construction 2.5, unconditional.** -/
theorem terminates_iff_isRat_uncond {f : ℚ⸨X⸩} : Terminates f ↔ IsRat f :=
  terminates_iff_isRat degreeDecreaseStep_holds

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.FormalStabilityFull
   ###################################################################### -/
section
/-!
# Theorem 3.6 (full): the formal stability theorem

This file completes **Theorem 3.6(i)** of the paper by identifying the *formal
predictions* used in `FormalStabilityI.lean` with the paper's *formal partial quotients*
`af_m` of Construction 2.5.

`FormalStabilityI.lean` proved that the real partial quotients of a governed sequence
`(aₙ)` eventually equal `⌊Gᵐ(A0ₙ)⌋`, where `A0ₙ = pval L K n` is the Poincaré truncation
of the governing series and `Gᵐ` is the *real* Gauss iteration.  What was missing is the
**commutation bridge**: that the real Gauss iteration applied to a sequence approximating
`L` tracks the *formal* Gauss iteration `Gᵐ L` on `Q((t))`, evaluated at `t = 1/n`:

  `realGaussIter m (aₙ) = pval (gaussIter m L) K n + O(n^{-q m})`.

Combined with floor stability this yields the paper's Theorem 3.6(i) in the sharp form

  `PQ_m(aₙ) = ⌊pval (gaussIter m L) K n⌋`  (for all large `n`),

and, under integer-valuedness of the formal partial quotients (Definition 3.2), the
literal identification with the formal partial quotient value

  `PQ_m(aₙ) = pval (af_m) K n`,  where `af_m = ⌊Gᵐ L⌋ = formalPartialQuotient m L`.

The hypotheses of the main theorem are exactly the paper's inputs: Poincaré governance
(Definition 3.1), non-degeneracy of the fractional parts of the formal complete quotients
(Lemma 5.1), integer-valuedness of the formal partial quotients (Definition 3.2), and the
finite error budget (the linear-in-`m` precision schedule `N0(m)` of the paper's Remark).
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-- Formal floor of the depth-`m` formal complete quotient (the polynomial part). -/
noncomputable def fFloor (L : ℚ⸨X⸩) (m : ℕ) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).floor (gaussIter m L)

/-- Formal fractional part of the depth-`m` formal complete quotient. -/
noncomputable def fFract (L : ℚ⸨X⸩) (m : ℕ) : ℚ⸨X⸩ :=
  (fieldLaurentGauss ℚ).fract (gaussIter m L)

theorem gaussIter_split (L : ℚ⸨X⸩) (m : ℕ) :
    gaussIter m L = fFloor L m + fFract L m := by
  simp [fFloor, fFract, GaussStructure.fract]

theorem pval_gaussIter_split (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (n : ℕ) :
    pval (gaussIter m L) K n = pval (fFloor L m) K n + pval (fFract L m) K n := by
  rw [← pval_add, ← gaussIter_split]

/-- `G^{m+1} L = (fFract L m)⁻¹` (the formal Gauss step). -/
theorem fFract_inv_eq (L : ℚ⸨X⸩) (m : ℕ) :
    gaussIter (m + 1) L = (fFract L m)⁻¹ := by
  rw [gaussIter_succ', fFract, GaussStructure.gauss, Ring.inverse_eq_inv']

/-! ## `pval` helper lemmas -/

/-
The value of the constant Laurent series `1` at any nonnegative truncation order.
-/
theorem pval_one (N : ℤ) (hN : 0 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    pval (1 : ℚ⸨X⸩) N n = 1 := by
  rw [ pval_eq_finset_sum ];
  rw [ Finset.sum_eq_single 0 ] <;> norm_num;
  · grind;
  · linarith

/-
**Formal inverse product estimate.**  For a nonzero series `h` of `t`-adic order `s`
with `1 ≤ s ≤ K`, the product of the truncated values of `h⁻¹` and `h` at order `K`
differs from `1` by `O(n^{-(K - s + 1)})`.  Consequence of `pval_mul_sub_bigOpow`
(with `M = K`, `N = K - s`) and `pval_one`.
-/
theorem pval_inv_mul_sub (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s : ℕ) (hs1 : 1 ≤ s) (hsK : s ≤ K)
    (hord : h.order = (s : ℤ)) :
    BigOpow (fun n => pval (h⁻¹) (K : ℤ) n * pval h (K : ℤ) n - 1) (-((K : ℤ) - s + 1)) := by
  have h_inv_mul_cancel : ∀ᶠ n : ℕ in atTop, pval (h⁻¹ * h) ((K:ℤ) - s) n = 1 := by
    rw [ inv_mul_cancel₀ hh ] ; exact Filter.eventually_atTop.mpr ⟨ 1, fun n hn => pval_one _ ( by linarith ) _ ( by linarith ) ⟩ ;
  have h_pval_mul_sub : BigOpow (fun n => pval (h⁻¹) K n * pval h K n - pval (h⁻¹ * h) ((K:ℤ) - s) n) (-(K - s + 1)) := by
    convert QPCF.pval_mul_sub_bigOpow ( h⁻¹ ) h ( ( K : ℤ ) - s ) K _ _ _ using 1 <;> norm_num [ hord ];
    · rw [ QPCF.order_laurent_inv ] <;> norm_num [ hh, hord ];
    · linarith;
  obtain ⟨ C, hC ⟩ := h_pval_mul_sub;
  exact ⟨ C, by filter_upwards [ hC, h_inv_mul_cancel ] with n hn hn'; aesop ⟩

/-
**Formal inverse approximation.**  With `h` as above and a lower bound
`c·n^{-M'} ≤ pval h K n` on the value, the truncated value of `h⁻¹` approximates the
reciprocal of the truncated value of `h`, with error `O(n^{-(K - s + 1 - M')})`.
-/
theorem pval_inv_approx (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s M' : ℕ) (c : ℝ) (hc : 0 < c)
    (hs1 : 1 ≤ s) (hsK : s ≤ K) (hbud : M' + s ≤ K + 1) (hord : h.order = (s : ℤ))
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M' ≤ pval h (K : ℤ) n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |pval (h⁻¹) (K : ℤ) n - (pval h (K : ℤ) n)⁻¹| ≤ C / (n : ℝ) ^ (K - s + 1 - M') := by
  -- Let's obtain the constant C' from the previous lemma.
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop, |pval h⁻¹ (K : ℤ) n * pval h (K : ℤ) n - 1| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) := by
    obtain ⟨ C', hC' ⟩ := pval_inv_mul_sub h hh K s hs1 hsK hord;
    exact ⟨ Max.max C' 0, le_max_right _ _, hC'.mono fun n hn => le_trans hn <| mul_le_mul_of_nonneg_right ( le_max_left _ _ ) <| by positivity ⟩;
  refine' ⟨ C' / c, div_nonneg hC'.1 hc.le, _ ⟩;
  filter_upwards [ hlow, hC'.2, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; simp_all +decide [ div_div ];
  -- Using the fact that $|pval h (K : ℤ) n| \geq c / (n : ℝ) ^ M'$, we can bound the expression.
  have h_bound : |pval h⁻¹ (K : ℤ) n * pval h (K : ℤ) n - 1| / |pval h (K : ℤ) n| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) / (c / (n : ℝ) ^ M') := by
    gcongr;
    · exact mul_nonneg hC'.1 ( by positivity );
    · convert hn' using 2 ; ring;
    · exact le_trans hn ( le_abs_self _ );
  convert h_bound using 1;
  · rw [ ← abs_div, sub_div, mul_div_cancel_right₀ _ ( ne_of_gt <| lt_of_lt_of_le ( by positivity ) hn ) ];
    ring;
  · rw [ show ( K : ℤ ) - s + 1 = ( K - s + 1 - M' : ℕ ) + M' by omega ] ; norm_num [ zpow_add₀, zpow_sub₀, hn''.ne' ] ; ring;
    simp +decide [ hn''.ne' ]

/-
Under integer-valuedness of the formal floor value and non-degeneracy of the formal
fractional-part value, the real fractional part of the evaluated formal complete quotient
equals the formal fractional-part value.
-/
theorem int_fract_pval_gaussIter (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in atTop, Int.fract (pval (gaussIter m L) K n) = pval (fFract L m) K n := by
  filter_upwards [ ‹∀ᶠ n in atTop, ∃ z : ℤ, pval ( fFloor L m ) K n = z›, hnondeg, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
  rw [ pval_gaussIter_split ];
  obtain ⟨ z, hz ⟩ := hn; simp +decide [ hz ] ;
  exact ⟨ le_trans ( by positivity ) hn'.1, lt_of_le_of_lt hn'.2 ( sub_lt_self _ ( by positivity ) ) ⟩

/-- The distance of the evaluated formal complete quotient to `ℤ` is at least
`c·n^{-M'}` — the non-degeneracy input for floor stability. -/
theorem pval_dist_int (L : ℚ⸨X⸩) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M' ≤ Int.fract (pval (gaussIter m L) K n) ∧
        Int.fract (pval (gaussIter m L) K n) ≤ 1 - c / (n : ℝ) ^ M' := by
  filter_upwards [int_fract_pval_gaussIter L m K c hc M' hint hnondeg, hnondeg] with n h1 h2
  rw [h1]; exact h2

/-! ## The commutation bridge -/

/-
**Commutation bridge (core of Theorem 3.6(i)).**  If a real sequence `r` approximates
the truncated governing series `pval L K n` to order `q 0`, then the real Gauss iteration
of `r` tracks the *formal* Gauss iteration `Gᵐ L`, evaluated at `t = 1/n`, with error
`O(n^{-q m})` for every depth `m ≤ D`.

The induction step reuses `bridge_step` (floor + inversion stability) together with the
formal-inverse approximation `pval_inv_approx`.

Hypotheses:
* `hbase` — the base approximation of `L` by `r` (from governance, Definition 3.1);
* `hne`, `hs`, `hsK`, `hs1` — non-termination and the `t`-adic orders `s m` of the formal
  fractional parts up to depth `D`;
* `hint` — integer-valuedness of the formal partial quotient values (Definition 3.2);
* `hnondeg` — non-degeneracy of the formal fractional-part values (Lemma 5.1);
* `hq`, `hqstep`, `hqK` — the finite error budget (the paper's precision schedule).
-/
theorem real_tracks_formal (L : ℚ⸨X⸩) (r : ℕ → ℝ) (D K : ℕ) (M s q : ℕ → ℕ) (c C0 : ℝ)
    (hc : 0 < c) (hC0 : 0 ≤ C0)
    (hbase : ∀ᶠ n : ℕ in atTop, |r n - pval L (K : ℤ) n| ≤ C0 / (n : ℝ) ^ q 0)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m < D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |realGaussIter m (r n) - pval (gaussIter m L) (K : ℤ) n| ≤
        C / (n : ℝ) ^ q m := by
  -- We proceed by induction on $m$.
  intro m hm
  induction' m with m ih;
  · grind +splitIndPred;
  · -- Apply the bridge step lemma to get the error bound for the next iteration.
    obtain ⟨C', hC', hbrid⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop,
      |(Int.fract (realGaussIter m (r n)))⁻¹ - (Int.fract (pval (gaussIter m L) (K : ℤ) n))⁻¹| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) := by
        obtain ⟨ C, hC₀, hC ⟩ := ih ( Nat.le_of_succ_le hm );
        have := @QPCF.bridge_step (fun n => realGaussIter m (r n)) (fun n => pval (gaussIter m L) (K : ℤ) n) (q m) (M m) c C hc hC₀ (by
        exact hq m ( Nat.le_of_succ_le hm )) hC (by
        apply_rules [ pval_dist_int ];
        linarith);
        exact this.2;
    -- Apply the inverse approximation lemma to get the error bound for the next iteration.
    obtain ⟨C'', hC'', hinv⟩ : ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ᶠ n : ℕ in atTop,
        |pval (gaussIter (m + 1) L) (K : ℤ) n - (pval (fFract L m) (K : ℤ) n)⁻¹| ≤ C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
          have := pval_inv_approx ( fFract L m ) ( hne m ( Nat.lt_of_succ_le hm ) ) K ( s m ) ( M m ) c hc ( hs1 m ( Nat.lt_of_succ_le hm ) ) ( hsK m ( Nat.lt_of_succ_le hm ) ) ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ) ] ) ( hs m ( Nat.lt_of_succ_le hm ) ) ( hnondeg m ( Nat.lt_of_succ_le hm ) |> Filter.Eventually.mono <| fun n hn => hn.1 );
          convert this using 6;
          rw [ fFract_inv_eq ];
    -- Combine the error bounds from the bridge step and the inverse approximation lemma.
    have h_combined : ∀ᶠ n : ℕ in atTop,
        |realGaussIter (m + 1) (r n) - pval (gaussIter (m + 1) L) (K : ℤ) n| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) + C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
          have h_combined : ∀ᶠ n : ℕ in atTop,
              Int.fract (pval (gaussIter m L) (K : ℤ) n) = pval (fFract L m) (K : ℤ) n := by
                apply int_fract_pval_gaussIter;
                exact hc;
                exact ‹∀ m ≤ D, ∀ᶠ n in atTop, ∃ z : ℤ, pval ( fFloor L m ) ( K : ℤ ) n = z› m ( Nat.le_of_succ_le hm );
                exact hnondeg m ( Nat.lt_of_succ_le hm );
          filter_upwards [ hbrid, hinv, h_combined, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' hn''';
          rw [ realGaussIter_succ_fract ];
          exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn, abs_le.mp hn', show ( Int.fract ( pval ( gaussIter m L ) ( K : ℤ ) n ) ) ⁻¹ = ( pval ( fFract L m ) ( K : ℤ ) n ) ⁻¹ by rw [ hn'' ] ], by linarith [ abs_le.mp hn, abs_le.mp hn', show ( Int.fract ( pval ( gaussIter m L ) ( K : ℤ ) n ) ) ⁻¹ = ( pval ( fFract L m ) ( K : ℤ ) n ) ⁻¹ by rw [ hn'' ] ] ⟩;
    refine' ⟨ C' + C'', add_nonneg hC' hC'', _ ⟩;
    filter_upwards [ h_combined, Filter.eventually_gt_atTop 0 ] with n hn hn';
    refine le_trans hn ?_;
    rw [ add_div ];
    gcongr;
    · exact_mod_cast hn';
    · exact le_tsub_of_add_le_left ( by linarith [ hqstep m ( Nat.lt_of_succ_le hm ) ] );
    · exact_mod_cast hn';
    · grind

/-! ## Theorem 3.6(i): sharp form -/

/-
**Theorem 3.6(i) (sharp form).**  For a sequence `(aₙ)` governed by `L` (with the
non-degeneracy, integrality and budget inputs of the paper), the real partial quotients
eventually equal the floor of the evaluated formal complete quotient `Gᵐ L`:

  `PQ_m(aₙ) = ⌊pval (gaussIter m L) K n⌋`.
-/
theorem full_stability_i_floor (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = (⌊pval (gaussIter m L) (K : ℤ) n⌋ : ℝ) := by
  intros m hm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter m (a n) - pval (gaussIter m L) (K : ℤ) n| ≤ C / (n : ℝ) ^ (q m) := by
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ n : ℕ in atTop, |a n - pval L (K : ℤ) n| ≤ C0 / (n : ℝ) ^ (q 0) := by
      obtain ⟨ C, hC ⟩ := hgov ( K : ℤ );
      refine' ⟨ Max.max C 0, le_max_right _ _, _ ⟩;
      filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn' ; refine le_trans hn ?_ ; norm_cast ; norm_num [ hn'.ne' ];
      exact mul_le_mul ( le_max_left _ _ ) ( inv_anti₀ ( by positivity ) ( mod_cast Nat.pow_le_pow_right hn' hq0 ) ) ( by positivity ) ( by positivity );
    apply QPCF.real_tracks_formal;
    any_goals tauto;
    exact fun m hm => hnondeg m hm.le;
  have := QPCF.pval_dist_int L m ( K : ℤ ) c hc ( M m ) ( by tauto ) ( by tauto );
  filter_upwards [ this, hC.2, Filter.eventually_gt_atTop 0, QPCF.floor_stability ( fun n => realGaussIter m ( a n ) ) ( fun n => pval ( gaussIter m L ) ( K : ℤ ) n ) ( q m ) ( M m ) c C hc ( by linarith [ hq m hm ] ) hC.2 this ] with n hn hn' hn'' hn''';
  convert congr_arg Int.cast hn''' using 1

/-
**Theorem 3.6(i) (literal form).**  Under the same hypotheses, the real partial
quotient equals the *formal partial quotient value* `af_m(n) = pval (⌊Gᵐ L⌋) n`.
-/
theorem full_stability_i (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m < D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hs1 : ∀ m < D, 1 ≤ s m)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (fFract L m) (K : ℤ) n ∧
        pval (fFract L m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = pval (formalPartialQuotient m L) (K : ℤ) n := by
  intro m hm;
  have := full_stability_i_floor a L hgov D K M s q c hc hq0 hne hs hsK hs1 hq hqstep hqK ‹_› ‹_› m hm;
  filter_upwards [ this, int_fract_pval_gaussIter L m K c hc ( M m ) ( by
    grind +extAll ) ( by
    exact hnondeg m hm ) ] with n hn hn';
  rw [ hn, Int.fract ] at *;
  linarith! [ pval_gaussIter_split L m K n ]

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.NonDegeneracy
   ###################################################################### -/
section
/-!
# Discharging the quantitative non-degeneracy hypothesis of Theorem 3.6(i)

The formal-stability route of `FormalStabilityI.lean` / `FormalStabilityFull.lean`
takes, as an *input*, a real-analytic non-degeneracy hypothesis on the evaluated formal
fractional parts:

  `c · n^{-M m} ≤ pval (fFract L m) K n ≤ 1 - c · n^{-M m}`  (for all large `n`),

for every depth `m ≤ D`.  This file **discharges** that hypothesis, reducing it to the
purely algebraic sign condition that each formal fractional part `{Gᵐ L}` has a *positive
leading coefficient*.

The formal fractional part `fFract L m = {Gᵐ L}` is a Laurent series supported on positive
exponents (`FormalGaussMap.order_fract_ge_one`), so when nonzero it has `t`-adic order
`s m ≥ 1` and its Poincaré evaluation behaves like

  `pval (fFract L m) K n = a_{s m} · n^{-s m} + O(n^{-(s m + 1)})`,

where `a_{s m} = (fFract L m).coeff (s m)` is the leading coefficient.  Hence
`pval (fFract L m) K n · n^{s m} → a_{s m}` and `pval (fFract L m) K n → 0`.  If
`a_{s m} > 0` these two limits give exactly the two-sided non-degeneracy bound with
`M m = s m` and `c = a_{s m} / 2` (uniformised over the finitely many depths `m ≤ D`).

The main results are:

* `pval_mul_pow_tendsto` / `pval_tendsto_zero` — the two asymptotics above;
* `pval_nondeg` — the per-series two-sided bound from a positive leading coefficient;
* `fFract_nondeg_uniform` — the uniform (over `m ≤ D`) non-degeneracy, matching the shape
  of the `hnondeg` input;
* `full_stability_i_of_pos_leading` — Theorem 3.6(i) with the real-analytic
  non-degeneracy input **replaced** by the algebraic positive-leading-coefficient
  condition.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped BigOperators LaurentSeries

/-! ## Asymptotics of the Poincaré evaluation of a positive-order series -/

/-
**Leading-term asymptotic.**  For a Laurent series `g` of `t`-adic order `s` with
`s ≤ K`, the Poincaré evaluation scaled by `n^s` converges to the leading coefficient:
`pval g K n · n^s → g.coeff s`.
-/
theorem pval_mul_pow_tendsto (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hsK : (s : ℤ) ≤ K) :
    Tendsto (fun n : ℕ => pval g K n * (n : ℝ) ^ s) atTop
      (nhds ((g.coeff (s : ℤ) : ℝ))) := by
  -- Since the series is finite, we can apply the limit to each term individually.
  have h_finite : ∀ᶠ n : ℕ in atTop, pval g K n * (n : ℝ) ^ s = ∑ k ∈ Finset.Icc (s : ℤ) K, (g.coeff k : ℝ) * (n : ℝ) ^ ((s : ℤ) - k) := by
    refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩;
    convert congr_arg ( · * ( n : ℝ ) ^ s ) ( QPCF.pval_eq_finset_sum g K n ) using 1;
    rw [ hord, Finset.sum_mul _ _ _ ] ; refine' Finset.sum_congr rfl fun x hx => _ ; rw [ mul_assoc, ← zpow_natCast, ← zpow_add₀ ( by positivity ) ] ; ring;
  rw [ Filter.tendsto_congr' h_finite ];
  convert tendsto_finset_sum _ fun k hk => ?_ using 1;
  case convert_9 => exact fun k => if k = s then ( g.coeff s : ℝ ) else 0;
  all_goals try infer_instance;
  · rw [ Finset.sum_eq_single ( s : ℤ ) ] <;> aesop;
  · split_ifs <;> simp_all +decide;
    convert tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero ( show ( s : ℤ ) - k < 0 by omega ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2;
    all_goals first | infer_instance | norm_num

/-
**Smallness of the evaluation.**  For a Laurent series `g` of positive `t`-adic order
`s ≥ 1`, its Poincaré evaluation tends to `0`.
-/
theorem pval_tendsto_zero (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hs1 : 1 ≤ s) :
    Tendsto (fun n : ℕ => pval g K n) atTop (nhds 0) := by
  have h_bound : ∃ C : ℝ, ∀ᶠ n in atTop, |pval g K n| ≤ C * (n : ℝ) ^ (-g.order : ℤ) := by
    convert QPCF.pval_bigOpow g K using 1;
  obtain ⟨ C, hC ⟩ := h_bound;
  refine' squeeze_zero_norm' _ _;
  use fun n => C * ( n : ℝ ) ^ ( -s : ℤ );
  · aesop;
  · convert tendsto_const_nhds.div_atTop ( tendsto_rpow_atTop ( by positivity : 0 < ( s : ℝ ) ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2 ; norm_cast ; norm_num;
    ring

/-
**Per-series non-degeneracy.**  If `g` has `t`-adic order `s` with `1 ≤ s ≤ K` and a
*positive* leading coefficient `g.coeff s > 0`, then its Poincaré evaluation stays a
definite (polynomially small) distance from both `0` and `1`:

  `c · n^{-s} ≤ pval g K n ≤ 1 - c · n^{-s}`   (for all large `n`),

with `c = g.coeff s / 2`.
-/
theorem pval_nondeg (g : ℚ⸨X⸩) (s : ℕ) (K : ℤ)
    (hord : g.order = (s : ℤ)) (hs1 : 1 ≤ s) (hsK : (s : ℤ) ≤ K)
    (hpos : 0 < (g.coeff (s : ℤ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ s ≤ pval g K n ∧ pval g K n ≤ 1 - c / (n : ℝ) ^ s := by
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ s ≤ pval g K n := by
    have := QPCF.pval_mul_pow_tendsto g s K hord hsK;
    exact ⟨ ( g.coeff s : ℝ ) / 2, half_pos hpos, by filter_upwards [ this.eventually ( lt_mem_nhds <| half_lt_self hpos ), Filter.eventually_gt_atTop 0 ] with n hn hn'; rw [ div_le_iff₀ ( by positivity ) ] ; linarith ⟩;
  -- From pval_tendsto_zero and c/(n^s)-->0, we get pval(g, K, n) + c/(n^s)-->0, hence eventually pval(g, K, n) + c/(n^s) < 1.
  have h_upper : ∀ᶠ n : ℕ in atTop, pval g K n + c / (n : ℝ) ^ s < 1 := by
    have h_upper : Filter.Tendsto (fun n : ℕ => pval g K n + c / (n : ℝ) ^ s) Filter.atTop (nhds 0) := by
      convert Filter.Tendsto.add ( pval_tendsto_zero g s K hord hs1 ) ( tendsto_const_nhds.div_atTop _ ) using 2;
      · ring;
      · exact Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop;
    exact h_upper.eventually ( gt_mem_nhds zero_lt_one );
  exact ⟨ c, hc_pos, by filter_upwards [ hc, h_upper ] with n hn hn' using ⟨ hn, by linarith ⟩ ⟩

/-! ## Uniform non-degeneracy over all depths `m ≤ D` -/

/-
**Uniform non-degeneracy (Lemma 5.1, quantitative form).**  If for every depth
`m ≤ D` the formal fractional part `fFract L m` has `t`-adic order `s m` with
`1 ≤ s m ≤ K` and a positive leading coefficient, then there is a *single* constant
`c > 0` witnessing the two-sided non-degeneracy at every depth, with exponent
`M m = s m`.  This is exactly the `hnondeg` input required by `full_stability_i`.
-/
theorem fFract_nondeg_uniform (L : ℚ⸨X⸩) (D : ℕ) (K : ℤ) (s : ℕ → ℕ)
    (hs : ∀ m ≤ D, (fFract L m).order = (s m : ℤ))
    (hs1 : ∀ m ≤ D, 1 ≤ s m)
    (hsK : ∀ m ≤ D, (s m : ℤ) ≤ K)
    (hpos : ∀ m ≤ D, 0 < ((fFract L m).coeff (s m : ℤ) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ s m ≤ pval (fFract L m) K n ∧
        pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ s m := by
  choose! C hC using fun m hm ↦ pval_nondeg ( fFract L m ) ( s m ) K ( hs m hm ) ( hs1 m hm ) ( hsK m hm ) ( hpos m hm );
  -- Choose `c` to be the minimum of the finitely many `C m` over `m ∈ Finset.range (D+1)`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ m ≤ D, c ≤ C m := by
    -- Since the set {C m | m ≤ D} is finite and nonempty, it must have a minimum element.
    obtain ⟨c, hc⟩ : ∃ c ∈ Set.image C (Finset.range (D + 1)), ∀ x ∈ Set.image C (Finset.range (D + 1)), c ≤ x := by
      exact ⟨ Finset.min' ( Finset.image C ( Finset.range ( D + 1 ) ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩, by simpa using Finset.min'_mem ( Finset.image C ( Finset.range ( D + 1 ) ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_range.mpr ( Nat.succ_pos _ ) ) ⟩, fun x hx => Finset.min'_le _ _ <| by simpa using hx ⟩;
    exact ⟨ c, by obtain ⟨ m, hm, rfl ⟩ := hc.1; exact hC m ( Finset.mem_range_succ_iff.mp hm ) |>.1, fun m hm => hc.2 _ <| Set.mem_image_of_mem _ <| Finset.mem_coe.mpr <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm ⟩;
  refine' ⟨ c, hc.1, fun m hm => _ ⟩;
  filter_upwards [ hC m hm |>.2, Filter.eventually_gt_atTop 0 ] with n hn hn' using ⟨ by simpa using hn.1.trans' ( div_le_div_of_nonneg_right ( hc.2 m hm ) ( by positivity ) ), by simpa using hn.2.trans ( sub_le_sub_left ( div_le_div_of_nonneg_right ( hc.2 m hm ) ( by positivity ) ) _ ) ⟩

/-! ## Theorem 3.6(i) with the non-degeneracy input discharged -/

/-- **Theorem 3.6(i), with quantitative non-degeneracy discharged.**  This is the literal
form `full_stability_i`, but the real-analytic non-degeneracy hypothesis `hnondeg` has
been *replaced* by the purely algebraic condition `hpos`: each formal fractional part
`{Gᵐ L}` (for `m ≤ D`) has a positive leading coefficient.  The precision exponents are
taken to be the `t`-adic orders themselves (`M m = s m`).

For a sequence `(aₙ)` governed by `L`, the real partial quotients eventually equal the
formal partial quotient values:  `PQ_m(aₙ) = pval (formalPartialQuotient m L) K n`. -/
theorem full_stability_i_of_pos_leading (a : ℕ → ℝ) (L : ℚ⸨X⸩) (hgov : Governs L a)
    (D K : ℕ) (s q : ℕ → ℕ) (hq0 : q 0 ≤ K + 1)
    (hne : ∀ m < D, fFract L m ≠ 0)
    (hs : ∀ m ≤ D, (fFract L m).order = (s m : ℤ))
    (hsK : ∀ m ≤ D, s m ≤ K)
    (hs1 : ∀ m ≤ D, 1 ≤ s m)
    (hpos : ∀ m ≤ D, 0 < ((fFract L m).coeff (s m : ℤ) : ℝ))
    (hq : ∀ m ≤ D, 2 * s m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * s m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + s m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      ∃ z : ℤ, pval (fFloor L m) (K : ℤ) n = (z : ℝ)) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      realPQ m (a n) = pval (formalPartialQuotient m L) (K : ℤ) n := by
  obtain ⟨c, hc, hnondeg⟩ :=
    fFract_nondeg_uniform L D (K : ℤ) s hs hs1
      (fun m hm => by exact_mod_cast hsK m hm) hpos
  exact full_stability_i a L hgov D K s s q c hc hq0
    (fun m hm => hne m hm)
    (fun m hm => hs m hm.le)
    (fun m hm => hsK m hm.le)
    (fun m hm => hs1 m hm.le)
    hq hqstep hqK hint hnondeg

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.OrderedFloor
   ###################################################################### -/
section
/-!
# The paper-faithful *ordered* formal floor (Definition 2.4 / Corollary 2.3)

The formalization elsewhere in this development uses a *naive* arithmetic formal floor
`afloorG F = truncLT 0 F + C ⌊F.coeff 0⌋` (`RequestProject.QPCF.Lemma52`), which rounds the
constant term to `⌊·⌋`.  This does **not** match the paper's formal floor of
Definition 2.4 (the quasi-polynomial of Corollary 2.3): when the constant term
`F.coeff 0` is an integer, the paper's floor subtracts `1` if the leading coefficient of
the strictly-positive-exponent tail is **negative** (Corollary 2.3, case `P(n) ∈ ℤ`).

Concretely: `⌊F(n)⌋` is the floor *in the `t`-infinitesimal ordering* of `ℚ((t))` (in which
`t > 0` is infinitesimal), i.e. the unique element `g` of `ℤ + t^{<0}·ℚ[t^{-1}]` with
`0 ≤ F - g < 1` for the ordering "positive ⇔ leading (lowest-order) coefficient positive".
This file introduces that ordered floor `ofloorG`, the ordered fractional part `ofractG`,
and the ordered Gauss map `ogaussG`, and proves the two facts that make the ordered map the
correct one for Theorem 3.6(i):

* `ofractG_order_nonneg` — the ordered fractional part is supported on exponents `≥ 0`;
* `ofractG_leadingCoeff_pos` — when nonzero, the ordered fractional part has a **positive**
  leading coefficient (so it is genuinely in `(0,1)` in the ordering).  This is exactly the
  non-degeneracy that fails for `afloorG`/the field floor on families such as `(1+t)^α`.

The naive `afloorG` differs from `ofloorG` by at most the constant `1`
(`ofloorG_eq_afloorG_or`), which is the source of the off-by-one error documented in
`RequestProject.QPCF.Section7Corrected`.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries

/-- The correction predicate of Corollary 2.3: the constant term is an integer **and** the
strictly-positive-exponent tail has a negative leading coefficient. -/
def ocorr (F : ℚ⸨X⸩) : Prop :=
  F.coeff 0 = (⌊F.coeff 0⌋ : ℚ) ∧ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0

noncomputable instance (F : ℚ⸨X⸩) : Decidable (ocorr F) := Classical.dec _

/-- The **ordered formal floor** (paper Definition 2.4 / Corollary 2.3): keep the
negative-exponent part, and take the integer part of the constant term with the
sign-correction of Corollary 2.3. -/
noncomputable def ofloorG (F : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (0 : ℤ) F +
    HahnSeries.C (if ocorr F then (⌊F.coeff 0⌋ - 1 : ℚ) else (⌊F.coeff 0⌋ : ℚ))

/-- The **ordered fractional part** `{F} = F - ⌊F⌋`. -/
noncomputable def ofractG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := F - ofloorG F

/-- The **ordered Gauss map** `G(F) = 1/{F}`. -/
noncomputable def ogaussG (F : ℚ⸨X⸩) : ℚ⸨X⸩ := (ofractG F)⁻¹

theorem ofloorG_add_ofractG (F : ℚ⸨X⸩) : ofloorG F + ofractG F = F := by
  simp [ofractG]

theorem ofractG_eq_inv_ogaussG (F : ℚ⸨X⸩) : ofractG F = (ogaussG F)⁻¹ := by
  rw [show ogaussG F = (ofractG F)⁻¹ from rfl, inv_inv]

/-- The ordered floor equals the naive arithmetic floor, or that minus `1`. -/
theorem ofloorG_eq_afloorG_or (F : ℚ⸨X⸩) :
    ofloorG F = afloorG F ∨ ofloorG F = afloorG F - HahnSeries.C (1 : ℚ) := by
  unfold ofloorG afloorG
  by_cases h : ocorr F
  · right; simp only [if_pos h]; rw [map_sub, map_one]; ring
  · left; simp only [if_neg h]

/-
The ordered fractional part is supported on nonnegative exponents.
-/
theorem ofractG_order_nonneg (F : ℚ⸨X⸩) : 0 ≤ (ofractG F).order := by
  by_contra h_neg_order;
  obtain ⟨h, hh⟩ : ∃ h : ℤ, (ofractG F).coeff h ≠ 0 ∧ h < 0 := by
    exact ⟨ _, by aesop_cat, lt_of_not_ge h_neg_order ⟩;
  unfold ofractG at hh; simp_all +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_truncLT ] ;
  unfold ofloorG at hh; simp_all +decide [ HahnSeries.coeff_truncLT ] ;
  split_ifs at hh <;> simp_all +decide [ HahnSeries.coeff_single ];
  · erw [ HahnSeries.coeff_single ] at hh ; aesop;
  · erw [ HahnSeries.coeff_single ] at hh ; aesop

/-
**Key non-degeneracy.**  When nonzero, the ordered fractional part has a positive
leading coefficient — it is genuinely in `(0,1)` for the `t`-infinitesimal ordering.
-/
theorem ofractG_leadingCoeff_pos (F : ℚ⸨X⸩) (h : ofractG F ≠ 0) :
    0 < (ofractG F).leadingCoeff := by
  by_cases h_coeff : F.coeff 0 = ⌊F.coeff 0⌋;
  · by_cases h_ocorr : ocorr F <;> simp +decide [ h_ocorr, ofractG ] at h ⊢;
    · have h_coeff_zero : (F - ofloorG F).coeff 0 = 1 := by
        unfold ocorr at h_ocorr; norm_num [ ofloorG ] at *;
        split_ifs <;> norm_num [ ocorr ] at *;
        · erw [ HahnSeries.coeff_single ] ; norm_num;
          linarith;
        · linarith [ ‹F.coeff 0 = ⌊F.coeff 0⌋ → 0 ≤ leadingCoeff ( F - ( truncLT 1 ) F ) › h_ocorr.1 ];
      rw [ HahnSeries.leadingCoeff ];
      rw [ show orderTop ( F - ofloorG F ) = 0 from _ ];
      · convert h_coeff_zero.symm ▸ zero_lt_one using 1;
      · refine' le_antisymm _ _;
        · exact HahnSeries.orderTop_le_of_coeff_ne_zero ( by simp +decide [ h_coeff_zero ] );
        · convert ofractG_order_nonneg F using 1;
          rw [ show ofractG F = F - ofloorG F from rfl ];
          grind +suggestions;
    · -- Since $ocorr F$ is false, we have $F - ofloorG F = F - truncLT 1 F$.
      have h_eq : F - ofloorG F = F - HahnSeries.truncLT 1 F := by
        unfold ofloorG at *; simp +decide [ h_ocorr, h_coeff.symm ] at *;
        ext i; by_cases hi : i = 0 <;> simp +decide [ hi, HahnSeries.coeff_truncLT ] ;
        · exact if_pos rfl;
        · split_ifs <;> simp_all +decide [ HahnSeries.coeff_single ];
          · erw [ HahnSeries.coeff_single ] ; aesop;
          · linarith;
          · interval_cases i ; contradiction;
          · erw [ HahnSeries.coeff_single ] ; aesop;
      simp +decide [ h_eq, ocorr ] at *;
      exact lt_of_le_of_ne ( h_ocorr h_coeff ) ( Ne.symm <| by intro H; simp_all +singlePass [ HahnSeries.leadingCoeff_eq_zero ] );
  · rw [ HahnSeries.leadingCoeff ];
    have h_coeff_pos : (ofractG F).coeff 0 = F.coeff 0 - ⌊F.coeff 0⌋ := by
      unfold ofractG ofloorG; simp +decide [ h_coeff ] ;
      split_ifs <;> simp_all +decide [ ocorr ];
      erw [ HahnSeries.coeff_single ] ; aesop;
    rw [ show orderTop ( ofractG F ) = 0 from ?_ ];
    · simp +zetaDelta at *;
      exact_mod_cast h_coeff_pos.symm ▸ Int.fract_pos.mpr h_coeff;
    · refine' le_antisymm _ _;
      · refine' le_trans ( HahnSeries.orderTop_le_of_coeff_ne_zero _ ) _ <;> norm_num [ h_coeff_pos, h ];
        exacts [ 0, by simpa [ h_coeff_pos ] using sub_ne_zero_of_ne h_coeff, by norm_num ];
      · convert ofractG_order_nonneg F using 1;
        simp +decide [ orderTop ];
        rw [ order ] ; aesop

/-
The ordered floor is a rational function (a Laurent polynomial plus a constant).
-/
theorem isRat_ofloorG (F : ℚ⸨X⸩) : IsRat (ofloorG F) := by
  cases' ofloorG_eq_afloorG_or F with h h;
  · exact h.symm ▸ isRat_afloorG F;
  · have h_isRat : IsRat (afloorG F) ∧ IsRat (HahnSeries.C (1 : ℚ)) := by
      exact ⟨ isRat_afloorG F, isRat_one ⟩;
    obtain ⟨ r₁, hr₁ ⟩ := h_isRat.1
    obtain ⟨ r₂, hr₂ ⟩ := h_isRat.2;
    exact ⟨ r₁ - r₂, by aesop ⟩

/-
If `G(F)` is rational then so is `F`.
-/
theorem isRat_of_ogaussG {F : ℚ⸨X⸩} (h : IsRat (ogaussG F)) : IsRat F := by
  rw [ ← ofloorG_add_ofractG F, ofractG_eq_inv_ogaussG F ];
  exact IsRat.add ( isRat_ofloorG F ) ( IsRat.inv h )

/-
`1 - {F}` is supported on nonnegative exponents.
-/
theorem oneSub_ofractG_order_nonneg (F : ℚ⸨X⸩) : 0 ≤ ((1 : ℚ⸨X⸩) - ofractG F).order := by
  -- By definition of `ofractG`, we know that `ofractG F` has nonnegative order.
  have h_order_nonneg : 0 ≤ (ofractG F).order := ofractG_order_nonneg F
  have h_order_neg : ∀ i : ℤ, i < 0 → (1 - ofractG F).coeff i = 0 := by
    intro i hi; rw [ HahnSeries.coeff_sub ] ; simp +decide [ hi, HahnSeries.coeff_one ] ;
    rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
    linarith;
  grind +suggestions

/-
**Upper non-degeneracy.**  `1 - {F}` has a positive leading coefficient: `{F} < 1` in
the `t`-infinitesimal ordering.  Together with `ofractG_leadingCoeff_pos` this is the
two-sided non-degeneracy `0 < {F} < 1` of the paper's Theorem 3.6(i), holding automatically
for the ordered floor.
-/
theorem oneSub_ofractG_leadingCoeff_pos (F : ℚ⸨X⸩) :
    0 < ((1 : ℚ⸨X⸩) - ofractG F).leadingCoeff := by
  unfold ofractG;
  by_cases h : ocorr F <;> simp_all +decide [ ofloorG ];
  · -- In this case, we have `F.coeff 0 = ⌊F.coeff 0⌋`, so `F - (truncLT 0) F - C (⌊F.coeff 0⌋ - 1) = C 1 + (F - truncLT 1 F)`.
    have h_case2 : 1 - (F - ((truncLT 0) F + HahnSeries.C (⌊F.coeff 0⌋ - 1 : ℚ))) = -(F - (truncLT 1) F) := by
      ext i; by_cases hi : i = 0 <;> simp_all +decide [ HahnSeries.coeff_truncLT ] ;
      · erw [ HahnSeries.coeff_single ] ; norm_num;
        linarith [ h.1, Int.floor_le ( F.coeff 0 ), Int.lt_floor_add_one ( F.coeff 0 ) ];
      · split_ifs <;> simp_all +decide [ HahnSeries.coeff_single ];
        · erw [ HahnSeries.coeff_single ] ; aesop;
        · linarith;
        · interval_cases i ; contradiction;
        · erw [ HahnSeries.coeff_single ] ; aesop;
    convert neg_pos.mpr ( show ( F - ( truncLT 1 ) F |> HahnSeries.leadingCoeff ) < 0 from ?_ ) using 1;
    · convert congr_arg HahnSeries.leadingCoeff h_case2 using 1;
      rw [ HahnSeries.leadingCoeff_neg ];
    · exact h.2;
  · -- Since $ocorr F$ is false, we have $F.coeff 0 \neq ⌊F.coeff 0⌋$, so $1 - (F.coeff 0 - ⌊F.coeff 0⌋)$ is positive.
    have h_leading_coeff_pos : 0 < (1 - (F.coeff 0 - ⌊F.coeff 0⌋) : ℚ) := by
      linarith [ Int.floor_le ( F.coeff 0 ), Int.lt_floor_add_one ( F.coeff 0 ) ];
    rw [ HahnSeries.leadingCoeff ];
    rw [ show orderTop ( 1 - ( F - ( ( truncLT 0 ) F + ↑⌊F.coeff 0⌋ ) ) ) = 0 from ?_ ];
    · simp +decide [ WithTop.recTopCoe, HahnSeries.coeff_one, HahnSeries.coeff_truncLT ];
      erw [ HahnSeries.coeff_single ] ; aesop;
    · refine' le_antisymm _ _;
      · refine' le_trans ( HahnSeries.orderTop_le_of_coeff_ne_zero _ ) _ <;> norm_num [ h_leading_coeff_pos.ne' ];
        exact 0;
        · convert h_leading_coeff_pos.ne' using 1;
          erw [ HahnSeries.coeff_single ] ; norm_num;
        · norm_num;
      · convert oneSub_ofractG_order_nonneg F using 1;
        rw [ show ofractG F = F - ( ( truncLT 0 ) F + ↑⌊F.coeff 0⌋ ) from ?_ ];
        · rw [ HahnSeries.orderTop ];
          split_ifs <;> simp_all +decide [ HahnSeries.order ];
        · unfold ofractG ofloorG; aesop;

/-- The complement `1 - {F}` of the ordered fractional part is nonzero: since `{F}` lies in
`[0,1)` for the `t`-infinitesimal ordering, it is never equal to the constant `1`. -/
theorem oneSub_ofractG_ne_zero (F : ℚ⸨X⸩) : (1 : ℚ⸨X⸩) - ofractG F ≠ 0 := by
  intro h
  have hpos := oneSub_ofractG_leadingCoeff_pos F
  rw [h] at hpos
  simp at hpos

/-
**Poincaré positivity from a positive leading coefficient.**  A Laurent series `H`
supported on nonnegative exponents with a positive leading coefficient has eventually
positive Poincaré value.  (`pval H K n · n^s → H.coeff s > 0`, and `n^s > 0`.)
-/
theorem pval_pos_of_leadingCoeff_pos (H : ℚ⸨X⸩) (hne : H ≠ 0) (hord : 0 ≤ H.order)
    (K : ℤ) (hK : H.order ≤ K) (hlead : 0 < H.leadingCoeff) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < pval H K n := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, H.order = s := by
    exact Int.eq_ofNat_of_zero_le hord;
  have h_lim : Filter.Tendsto (fun n : ℕ => pval H K n * (n : ℝ) ^ s) Filter.atTop (nhds ((H.coeff (s : ℤ) : ℝ))) := by
    exact pval_mul_pow_tendsto H s K hs ( by linarith );
  have h_pos : 0 < (H.coeff (s : ℤ) : ℝ) := by
    convert Rat.cast_pos.mpr hlead using 1;
    · rw [ H.leadingCoeff_eq, hs ];
    · infer_instance;
  filter_upwards [ h_lim.eventually ( lt_mem_nhds h_pos ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by nlinarith [ pow_pos ( by positivity : 0 < ( n : ℝ ) ) s ] ;

theorem isRat_of_ogaussG_iterate : ∀ (j : ℕ) {f : ℚ⸨X⸩},
    IsRat (ogaussG^[j] f) → IsRat f := by
  intro j f
  induction' j with j ih generalizing f
  · simp only [Function.iterate_zero, id]; exact id
  · intro h
    rw [Function.iterate_succ_apply'] at h
    exact ih (isRat_of_ogaussG h)

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.OrderedDegreeGrowth
   ###################################################################### -/
section
/-!
# Ordered-floor degree growth (Lemma 5.2 for the correct formal floor)

`RequestProject.QPCF.Lemma52` proves **Lemma 5.2** (infinitely many positive-degree formal
partial quotients, for an irrational governing series) for the *naive* arithmetic Gauss map
`agaussG`.  As documented in `RequestProject.QPCF.Section7Corrected`, the naive floor is not
the paper's formal floor (Definition 2.4); the correct one is the ordered floor `ofloorG`
(`RequestProject.QPCF.OrderedFloor`).  This file transports Lemma 5.2 to the **ordered** Gauss
map `ogaussG`:

  `ogaussG_order_infinitely_neg` — for irrational `L`, there are arbitrarily large depths `J`
  with `(ogaussG^[J] L).order < 0` (i.e. the `J`-th *ordered* formal partial quotient has
  positive degree).

The proof reduces to the already-proved arithmetic statement (`edeg_infinitely_pos`).  The
key observation is that in an all-`order ≥ 0` run the ordered map cannot perform a
sign-correction (a correction would create a pole two steps later, `ocorr_forces_pole`), so on
such a run the ordered map coincides with the arithmetic map
(`ogaussG_iterate_eq_agaussG_phase`).  Hence an infinite `order ≥ 0` tail would make the
arithmetic map's tail rational, contradicting irrationality.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries

/-- Away from a sign-correction, the ordered floor is the naive arithmetic floor. -/
theorem ofloorG_eq_afloorG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ofloorG F = afloorG F := by
  unfold ofloorG afloorG
  rw [if_neg h]

/-- Away from a sign-correction, the ordered fractional part is the naive one. -/
theorem ofractG_eq_afractG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ofractG F = afractG F := by
  unfold ofractG afractG
  rw [ofloorG_eq_afloorG_of_not_ocorr h]

/-- Away from a sign-correction, the ordered Gauss map is the naive arithmetic Gauss map. -/
theorem ogaussG_eq_agaussG_of_not_ocorr {F : ℚ⸨X⸩} (h : ¬ ocorr F) :
    ogaussG F = agaussG F := by
  unfold ogaussG agaussG
  rw [ofractG_eq_afractG_of_not_ocorr h]

/-
**A sign-correction forces a pole two steps later.**  If `g` has nonnegative `t`-adic
order and the ordered floor performs a correction at `g` (`ocorr g`), then
`ogaussG (ogaussG g)` has negative order.  (After the correction the ordered fractional part
is `1 + P` with `P` of positive order and negative leading coefficient; its inverse `h` has
constant term `1` and positive-exponent tail with *positive* leading coefficient, so `{h}`
has order `≥ 1`, whence `ogaussG h = {h}⁻¹` has negative order.)
-/
set_option maxHeartbeats 1600000 in
theorem ocorr_forces_pole {g : ℚ⸨X⸩} (hord : 0 ≤ g.order) (hcorr : ocorr g) :
    (ogaussG (ogaussG g)).order < 0 := by
  -- Since ocorr g, we have `ofractG g = 1 + P` for some `P` with `P.order ≥ 1` and `P.leadingCoeff < 0`.
  obtain ⟨P, hP⟩ : ∃ P : ℚ⸨X⸩, ofractG g = 1 + P ∧ 1 ≤ P.order ∧ P.leadingCoeff < 0 := by
    have hP : ofractG g = 1 + (g - HahnSeries.truncLT 1 g) := by
      unfold ocorr at hcorr;
      have h_ofractG : ofractG g = g - (HahnSeries.truncLT (0 : ℤ) g + HahnSeries.C (⌊g.coeff 0⌋ - 1 : ℚ)) := by
        unfold ofractG ofloorG;
        rw [ if_pos ];
        exact ⟨ hcorr.1, hcorr.2 ⟩;
      convert h_ofractG using 1;
      ext i; by_cases hi : i = 0 <;> simp +decide [ hi, HahnSeries.coeff_truncLT ] ; ring;
      · erw [ HahnSeries.coeff_single ] ; norm_num;
        linarith;
      · split_ifs <;> norm_num [ HahnSeries.coeff_single ];
        · erw [ HahnSeries.coeff_single ] ; norm_num [ hi ];
        · omega;
        · linarith;
        · erw [ HahnSeries.coeff_single ];
          lia;
    refine' ⟨ _, hP, _, _ ⟩;
    · by_cases h : g - HahnSeries.truncLT 1 g = 0;
      · unfold ocorr at hcorr; aesop;
      · have hP_order : ∀ i : ℤ, i < 1 → (g - HahnSeries.truncLT 1 g).coeff i = 0 := by
          intro i hi; rw [ HahnSeries.coeff_sub, HahnSeries.coeff_truncLT ] ; aesop;
        exact le_of_not_gt fun h' => by have := hP_order _ h'; exact absurd this ( HahnSeries.coeff_order_ne_zero h ) ;
    · exact hcorr.2;
  -- Since `ofractG g = 1 + P`, we have `ogaussG g = (1 + P)⁻¹`.
  have h_ogaussG_g : ogaussG g = (1 + P)⁻¹ := by
    rw [ ← hP.1, ogaussG ];
  -- Since `ogaussG g = (1 + P)⁻¹`, we have `h := ogaussG g = (1 + P)⁻¹`.
  set h : ℚ⸨X⸩ := (1 + P)⁻¹;
  have hh : ogaussG g = h := by
    exact h_ogaussG_g;
  have hh_order : h.order = 0 := by
    have hh_order : h.order = -(1 + P).order := by
      apply order_laurent_inv;
      intro H; simp_all +decide [ add_eq_zero_iff_eq_neg ] ;
      norm_num [ show P = -1 by linear_combination' H ] at hP;
    have hh_order : (1 + P).order = 0 := by
      have hh_order : (1 + P).coeff 0 = 1 := by
        have hh_order : P.coeff 0 = 0 := by
          exact not_not.mp fun h => by have := hP.2.1; exact absurd this (by
          exact not_le_of_gt ( lt_of_le_of_lt ( HahnSeries.order_le_of_coeff_ne_zero h ) ( by norm_num ) ));
        simp [hh_order];
      have hh_order : (1 + P).order ≤ 0 := by
        exact HahnSeries.order_le_of_coeff_ne_zero ( by aesop );
      have hh_order : (1 + P).order ≥ 0 := by
        have hh_order : (1 + P).order = (ofractG g).order := by
          rw [hP.left]
        exact hh_order.symm ▸ ofractG_order_nonneg g;
      exact le_antisymm ‹_› ‹_›;
    aesop;
  have hh_coeff : h.coeff 0 = 1 := by
    have hh_coeff : h.leadingCoeff * (1 + P).leadingCoeff = 1 := by
      have hh_coeff : h * (1 + P) = 1 := by
        rw [ inv_mul_cancel₀ ];
        intro H; simp_all +decide [ ofractG ] ;
        norm_num [ show P = -1 by linear_combination' H ] at *;
      rw [ ← HahnSeries.leadingCoeff_mul, hh_coeff, HahnSeries.leadingCoeff_one ];
    have hh_coeff : (1 + P).coeff 0 = 1 := by
      have hh_coeff : P.coeff 0 = 0 := by
        exact not_not.mp fun h => by
          have := hP.2.1
          exact absurd this (not_le_of_gt (lt_of_le_of_lt
            (HahnSeries.order_le_of_coeff_ne_zero h) (by norm_num)))
      simp [hh_coeff];
    have h1P_ne : (1 + P) ≠ 0 := by
      intro H; rw [H] at hh_coeff; simp at hh_coeff
    have hord1P : (1 + P).order = 0 := by
      have hinv : (1 + P)⁻¹.order = -(1 + P).order := order_laurent_inv (1 + P) h1P_ne
      rw [show (1 + P)⁻¹ = h from rfl, hh_order] at hinv
      linarith
    have hlcP : (1 + P).leadingCoeff = 1 := by
      rw [HahnSeries.leadingCoeff_eq, hord1P]; exact hh_coeff
    have hmul : h * (1 + P) = 1 := inv_mul_cancel₀ h1P_ne
    have hlch : h.leadingCoeff = 1 := by
      have hcong := congrArg HahnSeries.leadingCoeff hmul
      rw [HahnSeries.leadingCoeff_mul, hlcP, mul_one, HahnSeries.leadingCoeff_one] at hcong
      exact hcong
    rw [HahnSeries.leadingCoeff_eq, hh_order] at hlch
    exact hlch
  have hh_ne_zero : h ≠ 0 := by
    aesop;
  have hh_minus_one_order : 1 ≤ (h - 1).order := by
    have hh_minus_one_order : (h - 1) = -P * h := by
      grind;
    rw [ hh_minus_one_order, order_mul_eq ] <;> aesop;
  have hh_minus_one_ne_zero : h - 1 ≠ 0 := by
    intro H; simp_all +decide [ sub_eq_iff_eq_add ] ;;
  have hh_minus_one_leadingCoeff_pos : 0 < (h - 1).leadingCoeff := by
    have hh_minus_one_leadingCoeff_pos : (h - 1).leadingCoeff = (-P.leadingCoeff) * ((1 + P)⁻¹).leadingCoeff := by
      have hh_minus_one_leadingCoeff_pos : (h - 1) = (-P) * (1 + P)⁻¹ := by
        grind;
      rw [hh_minus_one_leadingCoeff_pos];
      rw [HahnSeries.leadingCoeff_mul];
      rw [ HahnSeries.leadingCoeff_neg ];
    have hh_minus_one_leadingCoeff_pos : (1 + P).leadingCoeff = 1 := by
      grind +suggestions;
    have hh_minus_one_leadingCoeff_pos : (1 + P) * (1 + P)⁻¹ = 1 := by
      grind +splitImp;
    replace hh_minus_one_leadingCoeff_pos := congr_arg leadingCoeff hh_minus_one_leadingCoeff_pos ; simp_all +decide [ HahnSeries.leadingCoeff_mul ];
  have hh_minus_one_leadingCoeff_pos : ¬ ocorr h := by
    unfold ocorr; simp_all +decide [ HahnSeries.truncLT ] ;
    convert hh_minus_one_leadingCoeff_pos.le using 1;
    congr! 2;
    ext i; by_cases hi : i = 0 <;> simp_all +decide [ HahnSeries.coeff_one ] ;
    grind +suggestions;
  have hh_minus_one_leadingCoeff_pos : ogaussG h = (h - 1)⁻¹ := by
    have hh_minus_one_leadingCoeff_pos : ofloorG h = 1 := by
      convert ofloorG_eq_afloorG_of_not_ocorr hh_minus_one_leadingCoeff_pos using 1;
      rw [ afloorG_eq_C_of_order_nonneg ] <;> aesop;
    exact hh_minus_one_leadingCoeff_pos ▸ rfl;
  rw [ hh, hh_minus_one_leadingCoeff_pos, order_laurent_inv ] <;> aesop

/-- On an all-`order ≥ 0` run starting at depth `N`, no sign-correction occurs. -/
theorem ordered_not_ocorr_in_phase {L : ℚ⸨X⸩} {N : ℕ}
    (H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order) :
    ∀ J, N ≤ J → ¬ ocorr (ogaussG^[J] L) := by
  intro J hJ hcorr
  have hpole : (ogaussG (ogaussG (ogaussG^[J] L))).order < 0 :=
    ocorr_forces_pole (H J hJ) hcorr
  have : ogaussG (ogaussG (ogaussG^[J] L)) = ogaussG^[J + 2] L := by
    rw [show J + 2 = J + 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  rw [this] at hpole
  exact absurd (H (J + 2) (by omega)) (by simpa using not_le.mpr hpole)

/-- On an all-`order ≥ 0` run starting at depth `N`, the ordered iterates coincide with the
arithmetic iterates of the depth-`N` value. -/
theorem ogaussG_iterate_eq_agaussG_phase {L : ℚ⸨X⸩} {N : ℕ}
    (H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order) :
    ∀ L' : ℕ, ogaussG^[N + L'] L = agaussG^[L'] (ogaussG^[N] L) := by
  intro L'
  induction' L' with L' ih
  · simp
  · rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      ← ih, ogaussG_eq_agaussG_of_not_ocorr
        (ordered_not_ocorr_in_phase H (N + L') (Nat.le_add_right _ _))]

/-- **Lemma 5.2 for the ordered floor.**  For an irrational `L`, there are arbitrarily large
depths `J` at which the ordered formal complete quotient `Gᴶ L` has negative `t`-adic order
(equivalently, the `J`-th ordered formal partial quotient has positive degree). -/
theorem ogaussG_order_infinitely_neg {L : ℚ⸨X⸩} (hL : ¬ IsRat L) :
    ∀ N : ℕ, ∃ J, N ≤ J ∧ (ogaussG^[J] L).order < 0 := by
  intro N
  by_contra hcon
  push_neg at hcon
  -- All iterates from `N` on have nonnegative order.
  have H : ∀ J, N ≤ J → 0 ≤ (ogaussG^[J] L).order := fun J hJ => hcon J hJ
  -- The depth-`N` value is irrational.
  have hgN : ¬ IsRat (ogaussG^[N] L) := fun h => hL (isRat_of_ogaussG_iterate N h)
  -- Arithmetic degree growth for the depth-`N` value gives an arithmetic pole.
  obtain ⟨j, _, hj⟩ := edeg_infinitely_pos hgN 0
  have hjneg : (agaussG^[j] (ogaussG^[N] L)).order < 0 := edeg_pos_iff.mp hj
  -- Transport it to an ordered pole at depth `N + j`, contradicting `H`.
  rw [← ogaussG_iterate_eq_agaussG_phase H j] at hjneg
  exact absurd (H (N + j) (Nat.le_add_right _ _)) (not_le.mpr hjneg)

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7Corrected
   ###################################################################### -/
section
/-!
# Theorem 7.1 (Collective unboundedness) for `(1+t)^α`: the corrected route

`RequestProject.QPCF.Section7Concrete` states Theorem 7.1 for `aₙ = ((n+1)/n)^α` as
`collective_unboundedness_ratPow`, reducing it to a single hypothesis `hstab` asserting that
the real partial quotients `realPQ J (aₙ)` eventually equal the value
`pval (afloorG (agaussG^[J] (1+t)^α)) K n` of one Laurent series built with the **naive**
arithmetic floor `afloorG`.

**That `hstab` is not satisfiable for `(1+t)^α`.**  Two independent obstructions:

1. *(Wrong floor — off by one.)*  The paper's formal floor (Definition 2.4 / Corollary 2.3)
   is the floor in the `t`-infinitesimal ordering of `ℚ((t))`, which — when the constant term
   is an integer — subtracts `1` if the leading coefficient of the positive-exponent tail is
   negative.  The naive `afloorG` omits this correction.  The two floors differ by exactly
   the constant `1` on such series (`ofloorG_eq_afloorG_or`); a concrete witness is recorded
   here as `afloorG_overpredicts`.  For `(1+t)^{1/3}` the correction is already needed at
   depth `1`, where the true `PQ_1 = 3n` but the naive prediction is `3n+1`.

2. *(Quasi-polynomials vs. a single Laurent series.)*  The paper's formal partial quotients
   `af_m(n)` are genuine *quasi-polynomials* (period `> 1`), stated per residue class
   `n ≡ r (mod M)` (Theorem 3.6(i)).  For `(1+t)^α` they really do have period `> 1`
   (e.g. `α = 1/3` gives `PQ_5 ≈ 3n/14`, period `14`).  A single Laurent series' `pval` is a
   period-`1` polynomial and cannot represent these.

So `collective_unboundedness_ratPow` is a *true implication* whose hypothesis is
unsatisfiable, hence useless.  This file gives the **sound** replacement:

* `collective_unboundedness_of_tendsto` — the correct general transfer: if there are
  infinitely many depths `J` at which `|realPQ J (aₙ)|` diverges (`Tendsto … atTop atTop`),
  then for every infinite `S ⊆ ℕ` the target unboundedness set is infinite.  This is exactly
  the topological core the paper uses, with a satisfiable hypothesis.
* `collective_unboundedness_ratPow_corrected` — Theorem 7.1 for `(1+t)^α`, reduced to the
  honest residual content `htend`: infinitely many diverging depths.  Unlike the old `hstab`,
  `htend` is *true* (the ordered formal continued fraction of `(1+t)^α` has infinitely many
  pole depths, at which `realPQ_J(aₙ) → ∞`).

The correct algebraic input the paper calls "positive leading coefficients" is discharged
here *for the ordered floor*: `ofractG_leadingCoeff_pos` (in `OrderedFloor`) shows the ordered
fractional part always has a positive leading coefficient, and `pval_ofractG_mem_Ioo` turns
this into the analytic non-degeneracy `0 < pval {Gᵐ L} < 1` used by Theorem 3.6(i).

What remains to make `htend` unconditional for `(1+t)^α` is the ordered-floor analog of
Theorem 3.6(i) (per residue class) together with the ordered-floor degree growth
(Lemma 5.2) — a larger construction recorded in `REMAINING_TO_VERIFY.md`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-! ## The corrected general transfer (satisfiable hypothesis) -/

/-- **Collective unboundedness, correct general form.**  If there are infinitely many depths
`J` at which `|realPQ J (a n)|` tends to `∞`, then for every infinite `S ⊆ ℕ` there are
infinitely many depths `J` with `{realPQ J (a n) : n ∈ S}` unbounded.

This is the topological core of Theorem 7.1 with a hypothesis that is actually satisfiable
(unlike the naive single-series `hstab`): `Tendsto (…) atTop atTop` at depth `J` means the
`J`-th real partial quotient grows without bound in `n`, which is what happens at the pole
depths of the (correct, ordered) formal continued fraction. -/
theorem collective_unboundedness_of_tendsto (a : ℕ → ℝ)
    (hinf : {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop}.Infinite)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  apply Set.Infinite.mono (s := {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop})
  · intro J hJ M
    have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ J (a n)| := hJ.eventually (eventually_gt_atTop M)
    obtain ⟨n, hnS, hMn⟩ :=
      ((frequently_atTop_of_infinite hS).and_eventually hev).exists
    exact ⟨n, hnS, hMn⟩
  · exact hinf

/-! ## Documentation: the naive arithmetic floor over-predicts -/

/-
A concrete witness that the naive arithmetic floor `afloorG` is **not** the paper's
formal floor.  For `F = 1 - t` (constant term the integer `1`, positive-exponent tail `-t`
with negative leading coefficient), the naive floor rounds the constant to `⌊1⌋ = 1`
(`afloorG F = C 1`), whereas the correct ordered floor applies the Corollary 2.3 correction
(`ofloorG F = 0`).  Evaluated, `F(n) = 1 - 1/n ∈ (0,1)` for `n ≥ 2`, so the true floor is
`0` — matching `ofloorG`, not `afloorG`.
-/
theorem afloorG_overpredicts :
    afloorG ((1 : ℚ⸨X⸩) - HahnSeries.single (1 : ℤ) (1 : ℚ)) = HahnSeries.C (1 : ℚ) ∧
    ofloorG ((1 : ℚ⸨X⸩) - HahnSeries.single (1 : ℤ) (1 : ℚ)) = 0 ∧
    ∀ n : ℕ, 2 ≤ n → ⌊(1 : ℝ) - 1 / (n : ℝ)⌋ = 0 := by
  refine' ⟨ _, _, _ ⟩;
  · unfold afloorG;
    ext ; norm_num [ HahnSeries.coeff_one, HahnSeries.coeff_single ];
    grind;
  · unfold ofloorG;
    unfold ocorr; simp +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single ] ;
    rw [ if_pos ];
    · ext ; simp +decide [ HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single ];
      grind;
    · rw [ show ( 1 - ( single 1 ) 1 - ( truncLT 1 ) ( 1 - ( single 1 ) 1 ) : ℚ⸨X⸩ ) = - ( single 1 ) 1 from ?_ ];
      · simp +decide [ HahnSeries.leadingCoeff ];
        simp +decide [ WithTop.recTopCoe ];
      · ext i ; by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;> simp +decide [ hi, hi' ];
  · exact fun n hn => Int.floor_eq_zero_iff.mpr ⟨ sub_nonneg.mpr <| div_le_self zero_le_one <| mod_cast by linarith, sub_lt_self _ <| by positivity ⟩

/-! ## The "positive leading coefficient" analytic input, discharged for the ordered floor -/

/-
**Non-degeneracy (analytic form), automatic for the ordered floor.**  For any `F` whose
ordered fractional part `{F} = ofractG F` is nonzero, and any truncation order `K` at least
its `t`-adic order, the Poincaré value `pval {F} K n` eventually lies strictly between `0`
and `1`.  This is the analytic non-degeneracy required by Theorem 3.6(i) — the paper's
"positive leading coefficient / distance from `ℤ`" hypothesis — and it holds *automatically*
because the ordered fractional part has positive leading coefficient
(`ofractG_leadingCoeff_pos`) and constant term `≤ 1`.
-/
theorem pval_ofractG_mem_Ioo (F : ℚ⸨X⸩) (h : ofractG F ≠ 0) (K : ℤ)
    (hK1 : (ofractG F).order ≤ K) (hK2 : ((1 : ℚ⸨X⸩) - ofractG F).order ≤ K) :
    ∀ᶠ n : ℕ in atTop, 0 < pval (ofractG F) K n ∧ pval (ofractG F) K n < 1 := by
  have h_pos : ∀ᶠ n : ℕ in atTop, 0 < pval (ofractG F) K n := by
    apply pval_pos_of_leadingCoeff_pos (ofractG F) h (ofractG_order_nonneg F) K hK1 (ofractG_leadingCoeff_pos F h);
  have h_neg : ∀ᶠ n : ℕ in atTop, 0 < pval (1 - ofractG F) K n := by
    apply pval_pos_of_leadingCoeff_pos (1 - ofractG F) (oneSub_ofractG_ne_zero F) (oneSub_ofractG_order_nonneg F) K hK2 (oneSub_ofractG_leadingCoeff_pos F);
  filter_upwards [ h_pos, h_neg, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'';
  simp_all +decide [ sub_eq_add_neg, pval_add, pval_neg, pval_one ];
  exact hn'.trans_le ( by rw [ pval_one K ( by linarith [ show 0 ≤ K from le_trans ( ofractG_order_nonneg F ) hK1 ] ) n ( by linarith ) ] )

/-! ## Theorem 7.1 for `(1+t)^α`, corrected -/

/-- **Theorem 7.1 (collective unboundedness), `aₙ = ((n+1)/n)^α`, corrected form.**

For `α ∈ ℚ ∖ ℤ` (`hα : α.den ≠ 1`) the governing series `(1+t)^α` is irrational
(`oneAddPow_not_isRat hα`) and governs `aₙ` (`oneAddPow_governs`).  Given the honest residual
input `htend` — infinitely many depths `J` at which `|realPQ J (aₙ)|` diverges — for every
infinite `S ⊆ ℕ` there are infinitely many depths at which `{PQ_J(aₙ) : n ∈ S}` is unbounded.

This replaces `collective_unboundedness_ratPow`, whose hypothesis `hstab` (a single Laurent
series with the naive floor) is unsatisfiable; see the module docstring and
`afloorG_overpredicts`.  `htend` is the *true* residual content: it holds because the ordered
formal continued fraction of `(1+t)^α` has infinitely many pole depths (verified
numerically), at which the real partial quotients grow without bound. -/
theorem collective_unboundedness_ratPow_corrected (α : ℚ)
    (htend : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  collective_unboundedness_of_tendsto (ratPowSeq α) htend S hS

/-- The set of *ordered* pole depths of an irrational `L` is infinite — the ordered-floor
degree growth (`ogaussG_order_infinitely_neg`, the correct Lemma 5.2). -/
theorem ordered_pole_depths_infinite {L : ℚ⸨X⸩} (hL : ¬ IsRat L) :
    {J : ℕ | (ogaussG^[J] L).order < 0}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨j, hj, hjneg⟩ := ogaussG_order_infinitely_neg hL (B + 1)
  have := hB (show j ∈ {J : ℕ | (ogaussG^[J] L).order < 0} from hjneg)
  omega

/-- **Theorem 7.1 for `(1+t)^α`, reduced to per-pole-depth real stability.**

Using the ordered-floor degree growth (`ordered_pole_depths_infinite`: infinitely many depths
`J` with `(ogaussG^[J] (1+t)^α).order < 0`), the only remaining input is `hstab`: at each such
*pole depth* the real partial quotient `|PQ_J(aₙ)|` diverges.  This isolates the honest
residual precisely — the ordered-floor analog of Theorem 3.6(i) (per residue class) at pole
depths — with the "infinitely many depths" and "positive leading coefficient / non-degeneracy"
inputs already discharged (`ordered_pole_depths_infinite`, `pval_ofractG_mem_Ioo`). -/
theorem collective_unboundedness_ratPow_of_pole_stability (α : ℚ) (hα : α.den ≠ 1)
    (hstab : ∀ J : ℕ, (ogaussG^[J] (oneAddPow α)).order < 0 →
        Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite := by
  have hinf : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite := by
    apply Set.Infinite.mono (s := {J : ℕ | (ogaussG^[J] (oneAddPow α)).order < 0})
    · intro J hJ; exact hstab J hJ
    · exact ordered_pole_depths_infinite (oneAddPow_not_isRat hα)
  exact collective_unboundedness_of_tendsto (ratPowSeq α) hinf S hS

/-- Companion record (unchanged from `Section7Concrete`): the governing hypotheses of the
concrete family are discharged — `(1+t)^α` is irrational and governs `((n+1)/n)^α`. -/
theorem ratPow_irrational_and_governed' (α : ℚ) (hα : α.den ≠ 1) :
    ¬ IsRat (oneAddPow α) ∧ Governs (oneAddPow α) (ratPowSeq α) :=
  ⟨oneAddPow_not_isRat hα, oneAddPow_governs α⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7Unconditional
   ###################################################################### -/
section
/-!
# Theorem 7.1 for `(1+t)^α`: reduction to the honest real continued-fraction inputs

`RequestProject.QPCF.Section7Corrected` reduces Theorem 7.1 for `aₙ = ((n+1)/n)^α` to a
hypothesis `hstab` phrased through the *ordered* single-Laurent-series Gauss map `ogaussG`.
That phrasing is not the paper's actual route: at a pole depth the ordered floor `ofloorG`
rounds only the **constant** term to an integer, while the paper's formal floor
(Definition 2.4 / Corollary 2.3) is the floor of the **whole** polynomial part
`⌊P(n)⌋` — an integer-valued *quasi-polynomial* in `n`, not a single Laurent series.  As a
consequence the ordered single-series Gauss iteration does **not** track the real continued
fraction of the truncated governing value at pole depths.

This file records the paper-faithful, `hint`-free reduction using **Theorem 3.6(i) in its
`⌊·⌋`-form** (`formal_stability_i_governs`): the real partial quotients of a Poincaré-governed
sequence equal `⌊Gᵐ(A0ₙ)⌋`, the floor of the real Gauss iteration of the truncated governing
value `A0ₙ = pval L n` (no formal-floor integrality input is required — the floor is manifestly
an integer).  Theorem 7.1 for `(1+t)^α` then reduces to two honest analytic facts about the
real continued fraction of `A0ₙ = pval ((1+t)^α) n`:

* **non-degeneracy** — each real Gauss iterate `Gᵐ(A0ₙ)` stays a definite distance from `ℤ`;
* **divergence** — at the depth `J` in question, `|Gᴶ(A0ₙ)| → ∞`.

These are exactly the paper's Section-7 inputs (via Lemma 5.1 non-degeneracy and Lemma 5.2
positive-degree). Establishing them for the specific value `A0ₙ = pval ((1+t)^α) n` for all
depths is the paper's per-residue-class quasi-polynomial continued-fraction analysis of
`(1+t)^α` (Construction 2.5 / Corollary 2.3 iterated); it is the sole remaining analytic
content and is documented in `REMAINING_TO_VERIFY.md`.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- If `|x n| → ∞` then `|⌊x n⌋| → ∞`, since `|(⌊x⌋ : ℝ)| ≥ |x| - 1`. -/
theorem tendsto_abs_floor_atTop {x : ℕ → ℝ}
    (hx : Tendsto (fun n => |x n|) atTop atTop) :
    Tendsto (fun n => |(⌊x n⌋ : ℝ)|) atTop atTop := by
  have hb : ∀ n, |x n| - 1 ≤ |(⌊x n⌋ : ℝ)| := by
    intro n
    have hlt : |x n - (⌊x n⌋ : ℝ)| < 1 := by
      rw [show x n - (⌊x n⌋ : ℝ) = Int.fract (x n) from by rw [Int.fract]]
      rw [abs_of_nonneg (Int.fract_nonneg _)]; exact Int.fract_lt_one _
    have := abs_sub_abs_le_abs_sub (x n) ((⌊x n⌋ : ℝ))
    linarith
  exact tendsto_atTop_mono hb (hx.atTop_add tendsto_const_nhds)

/-- **Theorem 7.1 for `(1+t)^α`, reduced to the real continued-fraction inputs.**

Let `α ∈ ℚ`.  Fix a depth `J`, a precision schedule `M, Nsched` and constant `c > 0`
satisfying the paper's error-budget conditions (`hbud`, `hsched`).  Assume the two honest
analytic facts about the real continued fraction of the truncated governing value
`A0ₙ = pval ((1+t)^α) (Nsched 0 - 1) n`:

* `hnondeg` — each real Gauss iterate `Gᵐ(A0ₙ)` (`m ≤ J`) is a distance `≥ c·n^{-M m}` from
  `ℤ` (its fractional part lies in `[c·n^{-M m}, 1 - c·n^{-M m}]`);
* `hdiv` — at depth `J`, `|Gᴶ(A0ₙ)| → ∞`.

Then `|PQ_J(((n+1)/n)^α)| → ∞`.  This is Theorem 3.6(i) (`formal_stability_i_governs`,
which needs no integrality hypothesis) combined with `tendsto_abs_floor_atTop`. -/
theorem hstab_ratPow_of_realCF (α : ℚ) (J : ℕ)
    (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ J, 2 * M m < Nsched m)
    (hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)) ∧
          Int.fract (realGaussIter m (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m)
    (hdiv : Tendsto (fun n => |realGaussIter J (pval (oneAddPow α) ((Nsched 0 : ℤ) - 1) n)|) atTop atTop) :
    Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop := by
  have hstab := formal_stability_i_governs (ratPowSeq α) (oneAddPow α) (oneAddPow_governs α)
    J M Nsched c hc hbud hsched hnondeg J le_rfl
  have hgoal := tendsto_abs_floor_atTop hdiv
  refine hgoal.congr' ?_
  filter_upwards [hstab] with n hn
  rw [hn]

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Example11
   ###################################################################### -/
section
/-!
# Example 1.1 / 3.9: the real continued fraction of the ζ(3)-tail `R_N = ∑_{k>N} k⁻³`

The paper's Example 1.1 records the first partial quotients of the tail of the defining
series for `ζ(3)`,
```
R_N = ∑_{k=N+1}^∞ 1/k³ ,
```
namely (for all sufficiently large `N`)
```
PQ₁(R_N) = 2N² + 2N,   PQ₂(R_N) = 1,   PQ₃(R_N) = 6N² + 6N + 7 .
```

The paper's *heuristic* is the Euler–Maclaurin governing series
`L(t) = ½t² − ½t³ + ¼t⁴ − … ∈ ℚ((t))` (with `t = 1/N`): it is Euler–Maclaurin that
"eventually controls the continued fraction".  Here we verify the first two partial
quotients **rigorously and directly from the defining series**, using three explicit
telescoping comparisons that are exactly the closed-form shadows of that Euler–Maclaurin
control:

* upper:   `R_N < 1/(2N²+2N)`         via `1/k³ < 1/((k−1)k(k+1))`;
* midpoint upper: `R_N < 2/(2N+1)²`   via `1/k³ < 2/(2k−1)² − 2/(2k+1)²`;
* lower:   `R_N > 1/(2N²+2N+1)`       via `1/k³ > 1/(2k²−2k+1) − 1/(2k²+2k+1)`.

The lower comparison works because `1/k³ − (1/(2k²−2k+1) − 1/(2k²+2k+1)) = 1/(k³(4k⁴+1)) > 0`,
i.e. the telescoping remainder is `O(k⁻⁷)` — the "comfortable margin" that Euler–Maclaurin
predicts and that makes the knife-edge value `2N²+2N` (rather than `2N²+2N+1`) come out
cleanly.

The real Gauss iteration `realGaussIter` and real partial quotients `realPQ` are those of
`FormalStabilityI.lean`; `realGaussIter (m+1) x = (Int.fract (realGaussIter m x))⁻¹`.

Note on the paper's displayed series: the coefficients `1/(6N⁴)`, `1/(30N⁶)` printed in
Example 1.1 are the bare Bernoulli numbers `B₂ = 1/6`, `|B₄| = 1/30`; the genuine
Euler–Maclaurin coefficients (which include the derivative factors) are `+1/(4N⁴)`,
`−1/(12N⁶)`.  This cosmetic slip does not affect any partial-quotient value: the numerics
`PQ₁ = 2N²+2N`, `PQ₂ = 1`, `PQ₃ = 6N²+6N+7` are unaffected and are what we verify.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators

/-- The tail of the defining series for `ζ(3)`: `R_N = ∑_{k=N+1}^∞ 1/k³`. -/
noncomputable def RTail (N : ℕ) : ℝ := ∑' k : ℕ, (1 : ℝ) / ((N : ℝ) + 1 + k) ^ 3

/-- The summand of `R_N`. -/
noncomputable def rterm (N : ℕ) (k : ℕ) : ℝ := (1 : ℝ) / ((N : ℝ) + 1 + k) ^ 3

/-- Upper telescoping sequence: `teleU N k = 1/(2(N+k)(N+1+k))`, with
`teleU N 0 = 1/(2N²+2N)`. -/
noncomputable def teleU (N : ℕ) (k : ℕ) : ℝ :=
  1 / (2 * ((N : ℝ) + k) * ((N : ℝ) + 1 + k))

/-- Lower telescoping sequence: `teleL N k = 1/(2(N+1+k)²−2(N+1+k)+1)`, with
`teleL N 0 = 1/(2N²+2N+1)`. -/
noncomputable def teleL (N : ℕ) (k : ℕ) : ℝ :=
  1 / (2 * ((N : ℝ) + 1 + k) ^ 2 - 2 * ((N : ℝ) + 1 + k) + 1)

/-- Midpoint telescoping sequence: `teleM N k = 2/(2(N+1+k)−1)²`, with
`teleM N 0 = 2/(2N+1)²`. -/
noncomputable def teleM (N : ℕ) (k : ℕ) : ℝ :=
  2 / (2 * ((N : ℝ) + 1 + k) - 1) ^ 2

/-! ## A general telescoping `HasSum` -/

/-
For a nonincreasing sequence of reals tending to `0`, the series of successive
differences `f k − f (k+1)` sums to `f 0`.
-/
theorem hasSum_telescoping (f : ℕ → ℝ) (hmono : ∀ k, f (k + 1) ≤ f k)
    (hlim : Tendsto f atTop (𝓝 0)) :
    HasSum (fun k => f k - f (k + 1)) (f 0) := by
  rw [ hasSum_iff_tendsto_nat_of_nonneg ];
  · convert hlim.const_sub ( f 0 ) using 1;
    · exact funext fun n => by rw [ Finset.sum_range_sub' ] ;
    · norm_num;
  · exact fun k => sub_nonneg_of_le <| hmono k

/-! ## Summability of the tail -/

theorem rterm_summable (N : ℕ) : Summable (rterm N) := by
  -- The series $\sum_{k=1}^\infty \frac{1}{k^3}$ is a convergent p-series with $p=3$.
  have h_pseries : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1) : ℝ) ^ 3) := by
    exact_mod_cast summable_nat_add_iff 1 |>.2 <| Real.summable_one_div_nat_pow.2 <| by norm_num;
  convert h_pseries.comp_injective ( add_left_injective N ) using 1;
  ext; simp [rterm];
  ring

/-! ## The three telescoping bounds -/

/-
Upper bound: `R_N < 1/(2N²+2N)`.
-/
theorem RTail_lt_upper {N : ℕ} (hN : 1 ≤ N) :
    RTail N < 1 / (2 * (N : ℝ) ^ 2 + 2 * N) := by
  -- Apply the telescoping series bound to the sum of $rterm N$.
  have h_telescope : ∑' k : ℕ, rterm N k < ∑' k : ℕ, (teleU N k - teleU N (k + 1)) := by
    apply_rules [ Summable.tsum_lt_tsum _, rterm_summable ];
    · unfold rterm teleU; norm_num; ring_nf;
      field_simp;
      nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ N ), pow_pos ( by norm_cast : ( 0 : ℝ ) < N ) 3 ];
    · refine' hasSum_telescoping _ _ _ |> HasSum.summable;
      · intro k; rw [ teleU, teleU ] ; rw [ div_le_div_iff₀ ] <;> norm_cast <;> nlinarith;
      · exact tendsto_const_nhds.div_atTop ( Filter.tendsto_atTop_mono ( fun k => by nlinarith ) tendsto_natCast_atTop_atTop );
    · intro k; norm_num [ rterm, teleU ] ; ring_nf;
      field_simp;
      nlinarith [ sq ( N : ℝ ), sq ( k : ℝ ), show ( N : ℝ ) ≥ 1 by norm_cast ];
  convert h_telescope using 1;
  rw [ hasSum_telescoping ( fun k => teleU N k ) ( fun k => ?_ ) ( ?_ ) |> HasSum.tsum_eq ];
  · unfold teleU; ring;
  · exact tendsto_const_nhds.div_atTop ( Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Nat.ceil ( x / 2 + 1 ), fun k hk => by nlinarith [ Nat.ceil_le.mp hk, show ( N : ℝ ) ≥ 1 by norm_cast ] ⟩ );
  · unfold teleU; norm_num; gcongr <;> nlinarith;

/-
Sharper upper bound: `R_N < 2/(2N+1)² = 1/(2N²+2N+½)`.
-/
theorem RTail_lt_mid {N : ℕ} (hN : 1 ≤ N) :
    RTail N < 2 / (2 * (N : ℝ) + 1) ^ 2 := by
  -- Apply the HasSum_telescoping theorem to the series g(k) = teleM N k - teleM N (k+1).
  have h_telescope : HasSum (fun k : ℕ => teleM N k - teleM N (k + 1)) (teleM N 0) := by
    apply hasSum_telescoping;
    · -- By simplifying, we can see that the inequality holds for all $k$.
      intro k
      simp [teleM];
      rw [ div_le_div_iff₀ ] <;> ring <;> nlinarith [ show ( N : ℝ ) ≥ 1 by norm_cast ];
    · refine' tendsto_const_nhds.div_atTop _;
      exact Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ <| Filter.Tendsto.const_mul_atTop zero_lt_two <| tendsto_const_nhds.add_atTop <| tendsto_natCast_atTop_atTop;
  -- Apply tsum_lt_tsum with f(k) = rterm N k and g(k) = teleM N k - teleM N (k+1).
  have h_tsum_lt_tsum : ∑' k : ℕ, rterm N k < ∑' k : ℕ, (teleM N k - teleM N (k + 1)) := by
    apply_rules [ Summable.tsum_lt_tsum ];
    · intro k; unfold rterm teleM; norm_num; ring_nf;
      field_simp;
      nlinarith only [ sq ( N : ℝ ), sq ( k : ℝ ), show ( N : ℝ ) ≥ 1 by norm_cast, show ( k : ℝ ) ≥ 0 by positivity, mul_nonneg ( Nat.cast_nonneg N : ( 0 : ℝ ) ≤ N ) ( Nat.cast_nonneg k : ( 0 : ℝ ) ≤ k ) ];
    · unfold rterm teleM; norm_num; ring_nf;
      field_simp;
      nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ N ), pow_pos ( by norm_cast : ( 0 : ℝ ) < N ) 3 ];
    · exact rterm_summable N;
    · exact h_telescope.summable;
  convert h_tsum_lt_tsum using 1;
  rw [ h_telescope.tsum_eq ] ; norm_num [ teleM ] ; ring;

/-
Lower bound: `R_N > 1/(2N²+2N+1)`.
-/
theorem RTail_gt_lower {N : ℕ} (hN : 1 ≤ N) :
    1 / (2 * (N : ℝ) ^ 2 + 2 * N + 1) < RTail N := by
  -- Set `g k := teleL N k - teleL N (k+1)`, where `teleL N k = 1/(2*((N:ℝ)+1+k)^2 - 2*((N:ℝ)+1+k) + 1)`.
  set g : ℕ → ℝ := fun k => teleL N k - teleL N (k + 1);
  -- By `hasSum_telescoping`, we have `HasSum g (teleL N 0)`.
  have h_hasSum_g : HasSum g (teleL N 0) := by
    apply hasSum_telescoping;
    · intro k; unfold teleL;
      exact one_div_le_one_div_of_le ( by ring_nf; positivity ) ( by push_cast; ring_nf; nlinarith );
    · refine' tendsto_const_nhds.div_atTop _;
      exact Filter.tendsto_atTop_atTop.mpr fun x => ⟨ Nat.ceil ( x + 1 ), fun n hn => by nlinarith [ Nat.ceil_le.mp hn ] ⟩;
  have h_summable_rterm : Summable (rterm N) := rterm_summable N
  -- By `tsum_lt_tsum`, we have `∑' k, g k < ∑' k, rterm N k`.
  have h_tsum_lt_tsum : ∑' k, g k < ∑' k, rterm N k := by
    apply_rules [ Summable.tsum_lt_tsum ];
    · intro k; unfold g rterm teleL; norm_num; ring_nf;
      field_simp;
      exact le_of_sub_nonneg ( by ring_nf; positivity );
    · unfold g teleL rterm; norm_num; ring_nf;
      rw [ inv_sub_inv, inv_eq_one_div, div_lt_div_iff₀ ] <;> nlinarith only [ show ( N : ℝ ) ≥ 1 by norm_cast, pow_pos ( show ( N : ℝ ) > 0 by positivity ) 3 ];
    · exact h_hasSum_g.summable;
  convert h_tsum_lt_tsum using 1 ; norm_num [ teleL ];
  rw [ h_hasSum_g.tsum_eq ] ; norm_num [ teleL ] ; ring

/-
Positivity of the tail.
-/
theorem RTail_pos {N : ℕ} (hN : 1 ≤ N) : 0 < RTail N := by
  exact lt_trans ( by positivity ) ( RTail_gt_lower hN )

/-! ## The partial quotients -/

/-
`R_N ∈ (0,1)`, hence `PQ₀(R_N) = 0`.
-/
theorem realPQ_zero_RTail {N : ℕ} (hN : 1 ≤ N) : realPQ 0 (RTail N) = 0 := by
  -- Since $0 \leq RTail N < 1$, we have $\lfloor RTail N \rfloor = 0$.
  have h_floor : ⌊RTail N⌋ = 0 := by
    exact Int.floor_eq_zero_iff.mpr ⟨ by linarith [ RTail_pos hN ], by linarith [ RTail_lt_upper hN, show ( 1 : ℝ ) / ( 2 * ( N : ℝ ) ^ 2 + 2 * N ) ≤ 1 by rw [ div_le_iff₀ ] <;> norm_cast <;> nlinarith ] ⟩;
  unfold realPQ; aesop;

/-
The first real Gauss iterate of `R_N` is `1/R_N`.
-/
theorem realGaussIter_one_RTail {N : ℕ} (hN : 1 ≤ N) :
    realGaussIter 1 (RTail N) = (RTail N)⁻¹ := by
  convert realGaussIter_succ_fract 0 ( RTail N ) using 1;
  rw [ show realGaussIter 0 ( RTail N ) = RTail N from rfl, Int.fract ];
  rw [ show ⌊RTail N⌋ = 0 from Int.floor_eq_zero_iff.mpr ⟨ by linarith [ RTail_pos hN ], by linarith [ RTail_lt_upper hN, show ( 1 : ℝ ) / ( 2 * ( N : ℝ ) ^ 2 + 2 * N ) < 1 from by rw [ div_lt_iff₀ ] <;> norm_cast <;> nlinarith ] ⟩ ] ; norm_num

/-
**`PQ₁(R_N) = 2N² + 2N`** for all `N ≥ 1` (Example 1.1).
-/
theorem realPQ_one_RTail {N : ℕ} (hN : 1 ≤ N) :
    realPQ 1 (RTail N) = 2 * (N : ℝ) ^ 2 + 2 * N := by
  -- From `realGaussIter_one_RTail hN : realGaussIter 1 (RTail N) = (RTail N)⁻¹`, rewrite the goal into `(⌊(RTail N)⁻¹⌋ : ℝ) = 2*N^2 + 2*N`.
  -- Unfold `realPQ` and use `push_cast` to make the floor cast to ℝ.
  -- Then prove the floor integer equality via `Int.floor_eq_iff` (nonneg form).
  unfold realPQ
  have hGauss : realGaussIter 1 (RTail N) = (RTail N)⁻¹ := realGaussIter_one_RTail hN
  rw [hGauss];
  -- Since $0 < RTail N < 1$, we have $⌊(RTail N)⁻¹⌋ = 2*N^2 + 2*N$.
  have h_floor : 2 * (N : ℝ) ^ 2 + 2 * N ≤ (RTail N)⁻¹ ∧ (RTail N)⁻¹ < 2 * (N : ℝ) ^ 2 + 2 * N + 1 := by
    constructor;
    · rw [ inv_eq_one_div, le_div_iff₀ ] <;> nlinarith [ show ( N : ℝ ) ≥ 1 by norm_cast, RTail_pos hN, show ( RTail N : ℝ ) < 1 / ( 2 * ( N : ℝ ) ^ 2 + 2 * N ) by exact RTail_lt_upper hN, mul_div_cancel₀ ( 1 : ℝ ) ( by positivity : ( 2 * ( N : ℝ ) ^ 2 + 2 * N ) ≠ 0 ) ];
    · have := RTail_gt_lower hN;
      simpa using inv_strictAnti₀ ( by positivity ) this;
  exact_mod_cast Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩

/-
The second real Gauss iterate of `R_N` is `(1/R_N − (2N²+2N))⁻¹`.
-/
theorem realGaussIter_two_RTail {N : ℕ} (hN : 1 ≤ N) :
    realGaussIter 2 (RTail N) = ((RTail N)⁻¹ - (2 * (N : ℝ) ^ 2 + 2 * N))⁻¹ := by
  rw [ ← realPQ_one_RTail hN ];
  convert realGaussIter_succ_fract 1 ( RTail N ) using 1;
  rw [ ← realGaussIter_one_RTail hN ];
  congr

/-
**`PQ₂(R_N) = 1`** for all `N ≥ 1` (Example 1.1).
-/
theorem realPQ_two_RTail {N : ℕ} (hN : 1 ≤ N) :
    realPQ 2 (RTail N) = 1 := by
  -- From `RTail_lt_mid hN : RTail N < 2/(2*(N:ℝ)+1)^2` we get `(RTail N)⁻¹ > (2*(N:ℝ)+1)^2/2 = 2*(N:ℝ)^2+2*N+1/2`, so `y = (RTail N)⁻¹ - (2*(N:ℝ)^2+2*N) > 1/2`.
  have hy_gt_half : (RTail N)⁻¹ > 2 * (N : ℝ) ^ 2 + 2 * N + 1 / 2 := by
    have hmid : RTail N < 1 / (2 * (N : ℝ) ^ 2 + 2 * N + 1 / 2) := by
      have h := RTail_lt_mid hN
      have heq : (2 : ℝ) / (2 * (N : ℝ) + 1) ^ 2 = 1 / (2 * (N : ℝ) ^ 2 + 2 * N + 1 / 2) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      rwa [heq] at h
    simpa using inv_strictAnti₀ ( RTail_pos hN ) hmid;
  -- From `RTail_gt_lower hN : 1/(2*(N:ℝ)^2+2*N+1) < RTail N` we get `(RTail N)⁻¹ < 2*(N:ℝ)^2+2*N+1`, so `y = (RTail N)⁻¹ - (2*(N:ℝ)^2+2*N) < 1`.
  have hy_lt_one : (RTail N)⁻¹ < 2 * (N : ℝ) ^ 2 + 2 * N + 1 := by
    have := RTail_gt_lower hN;
    simpa using inv_strictAnti₀ ( by positivity ) this;
  -- Let `y := (RTail N)⁻¹ - (2*(N:ℝ)^2+2*N)`. Then `1/2 < y < 1`.
  set y : ℝ := (RTail N)⁻¹ - (2 * (N : ℝ) ^ 2 + 2 * N)
  have hy_bounds : 1 / 2 < y ∧ y < 1 := by
    grind;
  -- From `1/2 < y < 1`, we get `1 < y⁻¹ < 2` by `one_lt_inv₀` and `inv_lt_one₀`.
  have hy_inv_bounds : 1 < y⁻¹ ∧ y⁻¹ < 2 := by
    exact ⟨ by rw [ lt_inv_comm₀ ] <;> norm_num <;> linarith, by rw [ inv_lt_comm₀ ] <;> norm_num <;> linarith ⟩;
  unfold realPQ; norm_num [ show ⌊y⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩, realGaussIter_two_RTail hN ] ;
  exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section8
   ###################################################################### -/
section
/-!
# Section 8 — Generalizations: the isomorphism over an arbitrary compactification

Section 8 of the paper observes that the profinite completion `Ẑ` is only *one* possible
domain for the governing families, and that **the whole isomorphism theorem goes through
verbatim** for any compactification of `ℕ` lying in the hierarchy between `Ẑ` and the
Stone–Čech growth `βℕ ∖ ℤ⁺` (§8.1, §8.2), and, more generally, for the Stone space
`γℕ(B)` of any *governing Boolean algebra* `B` of subsets of `ℤ⁺` (§8.3):
`S(γℕ)/∼ ≅ C(γℕ ∖ ℤ⁺, ℚ((t)))`.

This file makes that "same proof" statement precise and machine-checked.  It isolates the
**exact abstract properties** of `Ẑ` that the proof of the main theorem
(`RequestProject.QPCF.GoverningGeneral`) actually uses, namely:

* the domain `Y` is a **compact Hausdorff** space, and
* there is an evaluation map `ev : ℕ → Y` whose image **clusters at every point** — for
  every `r : Y` and every neighbourhood `U` of `r`, arbitrarily large `n` satisfy
  `ev n ∈ U` (`Clustering`).

Under just these two hypotheses we re-derive the full chain of results and obtain the ring
isomorphism

`governingCompactIso : (S ⧸ ker Φ) ≃+* C(Y, ℚ((t)))`  (`governingCompactIso`).

The paper's headline instance — governance over the profinite completion `Ẑ` — is then
recovered as the special case `ev = ZHat.ofNat` (`clustering_ZHat`,
`governingProfiniteIso`).  Every compactification in the §8.2 hierarchy for which the
naturals cluster at each point of its growth (`βℕ ∖ ℤ⁺`, and the Stone space of any
governing Boolean algebra of §8.3) is likewise an instance of `governingCompactIso`; only
the *concrete construction* of those specific spaces, and the verification of `Clustering`
for them, remains as an `L`-specific input (see `REMAINING_TO_VERIFY.md`).

All results here are `sorry`-free and use only the standard axioms.
-/

namespace QPCF
namespace Compactification

open HahnSeries Filter Topology
open scoped LaurentSeries WithZero
open WithZero

section Abstract

/- `Y` is the abstract compactification: a compact space.  (Hausdorffness is not needed
for the isomorphism; only compactness and the clustering of `ev` are used.) -/
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- **The clustering property of an evaluation map.**  `ev : ℕ → Y` clusters at every
point of `Y`: for every `r : Y` and every neighbourhood `U` of `r`, `ev n ∈ U` for
arbitrarily large `n`.  This is the single abstract fact about the density of the naturals
in the compactification that the isomorphism theorem uses. -/
def Clustering (ev : ℕ → Y) : Prop :=
  ∀ (r : Y) (U : Set Y), U ∈ 𝓝 r → ∃ᶠ n in atTop, ev n ∈ U

variable (ev : ℕ → Y)

include ev

/-- **Poincaré governance by a continuous family over the compactification `Y`.**
`(aₙ)` is governed by `F ∈ C(Y, ℚ((t)))` if for every order `N`,
`aₙ - ∑_{k ≤ N} F(ev n)_k n^{-k} = O(n^{-(N+1)})`. -/
def GovC (F : C(Y, ℚ⸨X⸩)) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpow (fun n => a n - pval (F (ev n)) N n) (-(N + 1))

/-! ## Uniform bounds over the compact space `Y` -/

/-- **Uniform coefficient bound.** -/
theorem coeff_uniform_bound (F : C(Y, ℚ⸨X⸩)) (k : ℤ) :
    ∃ B : ℝ, ∀ r : Y, |((F r).coeff k : ℝ)| ≤ B := by
  have hcont : Continuous (fun r : Y => |((F r).coeff k : ℝ)|) := by
    have h2 : Continuous (fun f : ℚ⸨X⸩ => f.coeff k) :=
      (LaurentSeries.uniformContinuous_coeff k).continuous
    fun_prop
  obtain ⟨r0, -, hr0⟩ :=
    (isCompact_univ (X := Y)).exists_isMaxOn ⟨ev 0, trivial⟩ hcont.continuousOn
  exact ⟨_, fun r => hr0 (Set.mem_univ r)⟩

omit ev in
/-- **Uniform order bound.** -/
theorem order_uniform_bound (F : C(Y, ℚ⸨X⸩)) :
    ∃ L : ℤ, ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0 := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : Y, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ r : Y, Valued.v (F r) ≤ WithZero.exp (m₀ : ℤ) := by
      have h_empty : ⋂ m : ℕ, {r : Y | Valued.v (F r) > WithZero.exp (m : ℤ)} = ∅ := by
        ext r
        simp [Set.mem_iInter];
        by_cases h : Valued.v ( F r ) = 0;
        · exact ⟨ 0, h.symm ▸ by simp +decide ⟩;
        · cases' h' : Valued.v ( F r ) with m hm;
          · contradiction;
          · cases' m with m hm;
            use Int.toNat m + 1;
            cases m <;> simp_all +decide [ WithZero.exp ];
            exact le_trans ( Int.negSucc_lt_zero _ |> le_of_lt ) ( by norm_num )
      contrapose! h_empty;
      apply_rules [ IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed ];
      · refine' directed_of_isDirected_le _;
        intro i j hij r hr; exact lt_of_le_of_lt ( WithZero.exp_le_exp.mpr ( mod_cast hij ) ) hr;
      · intro m;
        refine' IsClosed.isCompact _;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
      · intro m;
        convert isClosed_compl_iff.mpr ( Valued.isOpen_closedBall ℚ⸨X⸩ ( show ( WithZero.exp ( m : ℤ ) ) ≠ 0 from WithZero.exp_ne_zero ) |> IsOpen.preimage F.continuous ) using 1;
        ext; simp [Set.mem_setOf_eq];
    use m₀;
  use -m₀;
  intro r k hk;
  have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ( D := -m₀ ) ( f := F r );
  exact this.mp ( by simpa using hm₀ r ) k hk

/-- A finite-range uniform coefficient bound. -/
theorem coeff_uniform_bound_range (F : C(Y, ℚ⸨X⸩)) (Lb U : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : Y, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℝ, ∀ r : Y, ∀ k : ℤ, Lb ≤ k → k ≤ U → |((F r).coeff k : ℝ)| ≤ B k := by
    exact ⟨ fun k => Classical.choose ( coeff_uniform_bound ev F k ), fun r k hk₁ hk₂ => Classical.choose_spec ( coeff_uniform_bound ev F k ) r ⟩;
  exact ⟨ ∑ k ∈ Finset.Icc Lb U, |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r k hk₁ hk₂ => le_trans ( hB r k hk₁ hk₂ ) ( le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun x _ => abs_nonneg ( B x ) ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ⟩

/-! ## Basic closure properties -/

omit [CompactSpace Y] in
theorem GovC.zero : GovC ev (0 : C(Y, ℚ⸨X⸩)) (fun _ => 0) := by
  intro N
  have : (fun n => (0 : ℝ) - pval ((0 : C(Y, ℚ⸨X⸩)) (ev n)) N n)
      = fun n => (0 : ℝ) - pval (0 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.zero N

omit [CompactSpace Y] in
theorem GovC.one : GovC ev (1 : C(Y, ℚ⸨X⸩)) (fun _ => 1) := by
  intro N
  have : (fun n => (1 : ℝ) - pval ((1 : C(Y, ℚ⸨X⸩)) (ev n)) N n)
      = fun n => (1 : ℝ) - pval (1 : ℚ⸨X⸩) N n := by
    funext n; simp
  rw [this]; exact Governs.one N

omit [CompactSpace Y] in
theorem GovC.add {F G : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G b) : GovC ev (F + G) (fun n => a n + b n) := by
  intro N
  have key := BigOpow.add (hf N) (hg N)
  have hEq : (fun n => (a n + b n) - pval ((F + G) (ev n)) N n)
      = fun n => (a n - pval (F (ev n)) N n) + (b n - pval (G (ev n)) N n) := by
    funext n
    rw [ContinuousMap.add_apply, pval_add]; ring
  rw [hEq]; exact key

omit [CompactSpace Y] in
theorem GovC.neg {F : C(Y, ℚ⸨X⸩)} {a : ℕ → ℝ} (hf : GovC ev F a) :
    GovC ev (-F) (fun n => - a n) := by
  intro N
  obtain ⟨C, hC⟩ := hf N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hEq : (-a n) - pval ((-F) (ev n)) N n
      = -((a n) - pval (F (ev n)) N n) := by
    rw [ContinuousMap.neg_apply, pval_neg]; ring
  rw [hEq, abs_neg]; exact hn

/-- **The uniform Cauchy-product estimate.** -/
theorem pval_mul_sub_bigOpow_uniform (F G : C(Y, ℚ⸨X⸩)) (N M L : ℤ)
    (hLF : ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0)
    (hLG : ∀ r : Y, ∀ k : ℤ, k < L → (G r).coeff k = 0)
    (hM2 : N - L ≤ M) :
    BigOpow (fun n => pval (F (ev n)) M n * pval (G (ev n)) M n
        - pval (F (ev n) * G (ev n)) N n) (-(N + 1)) := by
  obtain ⟨B, hB0, hB⟩ := coeff_uniform_bound_range ev F L M
  obtain ⟨B', hB0', hB'⟩ := coeff_uniform_bound_range ev G L M
  set C := ((Finset.Icc L M).card * (Finset.Icc L M).card : ℝ) * (B * B') with hC_def;
  have h_bound : ∀ n ≥ 1, |pval (F (ev n)) M n * pval (G (ev n)) M n - pval (F (ev n) * G (ev n)) N n| ≤ C * (n : ℝ) ^ (-(N + 1)) := by
    intro n hn
    by_cases hfn : F (ev n) = 0 ∨ G (ev n) = 0;
    · cases hfn <;> simp +decide [ * ]; all_goals positivity;
    · have h_order : (F (ev n)).order ≥ L ∧ (G (ev n)).order ≥ L := by
        constructor <;> contrapose! hfn;
        · exact Or.inl <| by_contra fun h => absurd ( hLF ( ev n ) _ hfn ) ( by simpa using mt HahnSeries.coeff_order_eq_zero.mp h );
        · exact Or.inr <| by_contra fun h => by have := hLG ( ev n ) ( order ( G ( ev n ) ) ) hfn; exact absurd this ( by simp +decide [ h, coeff_order_eq_zero ] ) ;
      have h_bound : ∀ i ∈ Finset.Icc (order (F (ev n))) M, ∀ j ∈ Finset.Icc (order (G (ev n))) M, |((F (ev n)).coeff i : ℝ)| * |((G (ev n)).coeff j : ℝ)| ≤ B * B' := by
        exact fun i hi j hj => mul_le_mul ( hB _ _ ( by linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith [ Finset.mem_Icc.mp hi ] ) ) ( hB' _ _ ( by linarith [ Finset.mem_Icc.mp hj ] ) ( by linarith [ Finset.mem_Icc.mp hj ] ) ) ( by positivity ) ( by positivity );
      have h_sum_bound : ∑ i ∈ Finset.Icc (order (F (ev n))) M, ∑ j ∈ Finset.Icc (order (G (ev n))) M, (if i + j > N then |((F (ev n)).coeff i : ℝ)| * |((G (ev n)).coeff j : ℝ)| else 0) ≤ (Finset.Icc L M).card * (Finset.Icc L M).card * (B * B') := by
        refine' le_trans ( Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => _ ) _;
        use fun i j => B * B';
        · split_ifs <;> [ exact h_bound i hi j hj; exact mul_nonneg hB0 hB0' ];
        · simp +decide [ mul_assoc, mul_comm, mul_left_comm ];
          gcongr <;> omega;
      convert le_trans ( pval_mul_sub_pointwise ( F ( ev n ) ) ( G ( ev n ) ) N M ?_ ?_ n hn ) ( mul_le_mul_of_nonneg_right h_sum_bound <| by positivity ) using 1; all_goals linarith;
  exact ⟨ C, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => h_bound n hn ⟩ ⟩

/-- **A uniform `O`-bound for the truncated Poincaré sums of a continuous family.** -/
theorem pval_bigOpow_uniform (F : C(Y, ℚ⸨X⸩)) (M L : ℤ)
    (hL : ∀ r : Y, ∀ k : ℤ, k < L → (F r).coeff k = 0) :
    BigOpow (fun n => pval (F (ev n)) M n) (-L) := by
  have h_pval_finite : ∀ n : ℕ, |pval (F (ev n)) M n| ≤ (∑ k ∈ Finset.Icc L M, |((F (ev n)).coeff k : ℝ)| * (n : ℝ) ^ (-k)) := by
    intro n; rw [ pval_eq_finset_sum ] ; simp +decide ;
    refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) _;
    refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
    rotate_left;
    exact Finset.Icc ( order ( F ( ev n ) ) ) M |> Finset.filter fun k => k ≥ L;
    · exact fun x hx => Finset.mem_Icc.mpr ⟨ Finset.mem_filter.mp hx |>.2, Finset.mem_Icc.mp ( Finset.mem_filter.mp hx |>.1 ) |>.2 ⟩;
    · exact fun _ _ _ => by positivity;
    · rw [ Finset.sum_filter ];
      gcongr with k hk;
      by_cases hk' : k ≥ L <;> simp [ hk' ];
      rw [ hL ( ev n ) k (by omega) ]; simp
  obtain ⟨ B, hB₀, hB ⟩ := coeff_uniform_bound_range ev F L M;
  have h_sum_bound : ∀ n : ℕ, n ≥ 1 → |pval (F (ev n)) M n| ≤ (∑ k ∈ Finset.Icc L M, B * (n : ℝ) ^ (-L)) := by
    exact fun n hn => le_trans ( h_pval_finite n ) ( Finset.sum_le_sum fun k hk => mul_le_mul ( hB _ _ ( Finset.mem_Icc.mp hk |>.1 ) ( Finset.mem_Icc.mp hk |>.2 ) ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn ) ( by linarith [ Finset.mem_Icc.mp hk |>.1, Finset.mem_Icc.mp hk |>.2 ] ) ) ( by positivity ) ( by positivity ) );
  refine ⟨ ∑ k ∈ Finset.Icc L M, B, ?_ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn using le_trans ( h_sum_bound n hn ) ( by rw [ Finset.sum_mul _ _ _ ] )

theorem GovC.mul {F G : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G b) : GovC ev (F * G) (fun n => a n * b n) := by
  obtain ⟨ LF, hLF ⟩ := order_uniform_bound F
  obtain ⟨ LG, hLG ⟩ := order_uniform_bound G
  set L := min LF LG with hL_def;
  intro N
  set M := max N (max (N - L) 1) with hM_def;
  convert BigOpow.add ( BigOpow.add ( BigOpow.add ( pval_mul_sub_bigOpow_uniform ev F G N M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ( by omega ) ) ( BigOpow.mul ( pval_bigOpow_uniform ev F M L ( fun r k hk => hLF r k ( lt_of_lt_of_le hk ( min_le_left _ _ ) ) ) ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( pval_bigOpow_uniform ev G M L ( fun r k hk => hLG r k ( lt_of_lt_of_le hk ( min_le_right _ _ ) ) ) ) |> fun h => BigOpow.mono h ( by omega ) ) ) ( BigOpow.mul ( hf M ) ( hg M ) |> fun h => BigOpow.mono h ( by omega ) ) using 1;
  ext; ring!;

/-! ## Uniqueness -/

omit ev [CompactSpace Y] in
/-- Pullback of `coeff_fiber_nhds` along a continuous family `H : Y → ℚ((t))`. -/
theorem coeff_fiber_mem_nhds (H : C(Y, ℚ⸨X⸩)) (k : ℤ) (r₀ : Y) :
    {r : Y | (H r).coeff k = (H r₀).coeff k} ∈ 𝓝 r₀ :=
  H.continuous.continuousAt (QPCF.coeff_fiber_nhds k (H r₀))

omit ev [CompactSpace Y] in
/-- The closed valuation ball pulls back to a neighbourhood on `Y`. -/
theorem vball_mem_nhds (H : C(Y, ℚ⸨X⸩)) (r₀ : Y) (γ : ℤᵐ⁰) (hγ : γ ≠ 0)
    (hle : Valued.v (H r₀) ≤ γ) : {r : Y | Valued.v (H r) ≤ γ} ∈ 𝓝 r₀ :=
  ((Valued.isOpen_closedBall ℚ⸨X⸩ hγ).preimage H.continuous).mem_nhds hle

variable (hclus : Clustering ev)

include hclus

omit [CompactSpace Y] in
/-- **The analytic core of uniqueness.**  If a continuous family `H` has the property that
its truncated Poincaré sums along `ℕ` are `O(n^{-(N+1)})` at every order `N`, then `H = 0`.
This is where the clustering hypothesis enters: the naturals cluster at each point of `Y`. -/
theorem eq_zero_of_govNull (H : C(Y, ℚ⸨X⸩))
    (hN : ∀ N : ℤ, BigOpow (fun n => pval (H (ev n)) N n) (-(N + 1))) : H = 0 := by
  by_contra h_nonzero
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Y, H r₀ ≠ 0 :=
    not_forall.mp fun h => h_nonzero <| ContinuousMap.ext h
  obtain ⟨k₀, c, hc0, hck, hclt⟩ :
      ∃ k₀ : ℤ, ∃ c : ℚ, c ≠ 0 ∧ (H r₀).coeff k₀ = c ∧ ∀ j < k₀, (H r₀).coeff j = 0 :=
    ⟨(H r₀).order, _, mt HahnSeries.coeff_order_eq_zero.mp hr₀, rfl,
      fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj⟩
  -- The clopen neighbourhood on which the leading data is constant.
  have hVmem : {r : Y | (H r).coeff k₀ = c} ∩ {r : Y | Valued.v (H r) ≤ WithZero.exp (-k₀)} ∈ 𝓝 r₀ := by
    refine Filter.inter_mem ?_ ?_
    · have h := coeff_fiber_mem_nhds H k₀ r₀
      simpa only [hck] using h
    · apply vball_mem_nhds
      · exact WithZero.exp_ne_zero
      · rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]; exact hclt
  have hfreq : ∃ᶠ n in atTop, ev n ∈ {r : Y | (H r).coeff k₀ = c} ∩ {r : Y | Valued.v (H r) ≤ WithZero.exp (-k₀)} :=
    hclus r₀ _ hVmem
  -- Governance bound at order `k₀`.
  obtain ⟨Cst, hCst⟩ := hN k₀
  have hcpos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc0)
  -- On the clustering set, and for `n ≥ 1`, the truncated sum is exactly `c·n^{-k₀}`.
  have hbad : ∃ᶠ (n : ℕ) in atTop, |(c : ℝ)| * (n : ℝ) ≤ Cst := by
    refine (hfreq.and_eventually (hCst.and (eventually_gt_atTop 0))).mono ?_
    rintro n ⟨hnV, hnC, hnpos⟩
    obtain ⟨hc_eq, hc_zero'⟩ := hnV
    have hc_eq : (H (ev n)).coeff k₀ = c := hc_eq
    have hc_zero : ∀ j < k₀, (H (ev n)).coeff j = 0 :=
      (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (f := H (ev n)) (D := k₀)).mp hc_zero'
    have hpv : pval (H (ev n)) k₀ n = (c : ℝ) * (n : ℝ) ^ (-k₀) := by
      rw [pval_eq_finset_sum]
      rw [Finset.sum_eq_single k₀]
      · rw [hc_eq]
      · intro j hjmem hjne
        have hjle : j ≤ k₀ := (Finset.mem_Icc.mp hjmem).2
        rw [hc_zero j (lt_of_le_of_ne hjle hjne)]; simp
      · intro h
        exfalso
        have hord : (H (ev n)).order ≤ k₀ :=
          HahnSeries.order_le_of_coeff_ne_zero (g := k₀) (by rw [hc_eq]; exact hc0)
        rw [Finset.mem_Icc] at h
        exact h ⟨hord, le_refl _⟩
    have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hbnd : |pval (H (ev n)) k₀ n| ≤ Cst * (n : ℝ) ^ (-(k₀ + 1)) := hnC
    rw [hpv] at hbnd
    have habs : |(c : ℝ) * (n : ℝ) ^ (-k₀)| = |(c : ℝ)| * (n : ℝ) ^ (-k₀) := by
      rw [abs_mul, abs_of_nonneg (zpow_nonneg (le_of_lt hnpos') _)]
    rw [habs] at hbnd
    have hmul := mul_le_mul_of_nonneg_right hbnd (le_of_lt (zpow_pos hnpos' (k₀ + 1)))
    have hL : (n : ℝ) ^ (-k₀) * (n : ℝ) ^ (k₀ + 1) = (n : ℝ) := by
      rw [← zpow_add₀ (ne_of_gt hnpos'), show -k₀ + (k₀ + 1) = 1 by ring, zpow_one]
    have hR : (n : ℝ) ^ (-(k₀ + 1)) * (n : ℝ) ^ (k₀ + 1) = 1 := by
      rw [← zpow_add₀ (ne_of_gt hnpos'), show -(k₀ + 1) + (k₀ + 1) = 0 by ring, zpow_zero]
    rw [mul_assoc, mul_assoc, hL, hR, mul_one] at hmul
    exact hmul
  -- But `|c|·n → ∞`, contradiction.
  have hdiv : Filter.Tendsto (fun n : ℕ => |(c : ℝ)| * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcpos tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ (n : ℕ) in atTop, Cst < |(c : ℝ)| * (n : ℝ) := hdiv.eventually_gt_atTop Cst
  obtain ⟨n, hn1, hn2⟩ := (hbad.and_eventually hev).exists
  linarith

omit [CompactSpace Y] in
/-- **Uniqueness of the governing family.** -/
theorem GovC.unique {F G : C(Y, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hf : GovC ev F a) (hg : GovC ev G a) : F = G := by
  have hH : ∀ N : ℤ, BigOpow (fun n => pval ((F - G) (ev n)) N n) (-(N + 1)) := by
    intro N
    obtain ⟨C₁, hC₁⟩ := hf N
    obtain ⟨C₂, hC₂⟩ := hg N
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with n hn₁ hn₂
    have hpv : pval ((F - G) (ev n)) N n
        = pval (F (ev n)) N n - pval (G (ev n)) N n := by
      rw [ContinuousMap.sub_apply,
        show F (ev n) - G (ev n) = F (ev n) + (- G (ev n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv]
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]
  have hz : F - G = 0 := eq_zero_of_govNull ev hclus (F - G) hH
  rw [← sub_eq_zero]; exact hz

/-! ## Realizability -/

omit hclus in
/-- **Uniform Borel diagonal bound.** -/
theorem borel_diag_bigOpow (F : C(Y, ℚ⸨X⸩)) (N : ℤ) :
    BigOpow (fun n => borelSeq (F (ev n)) n - pval (F (ev n)) N n) (-(N + 1)) := by
  by_contra h;
  exact h <| by
    let ⟨L, hL⟩ := order_uniform_bound F
    let ⟨B, hB0, hB⟩ := coeff_uniform_bound_range ev F L (max N 0 + 1)
    have hBall : ∀ n : ℕ, ∀ k : ℤ, k ≤ max N 0 + 1 → |((F (ev n)).coeff k : ℝ)| ≤ B := by
      exact fun n k hk => if hk' : k < L then by simp +decide [ hL _ _ hk' ] ; linarith else hB _ _ ( le_of_not_gt hk' ) hk
    refine' ⟨ ( Finset.Icc ( N + 1 ) ( Max.max N 0 + 1 ) ).card * B + 2, Filter.eventually_atTop.mpr ⟨ ⌈ ( B + 1 ) * 2 ^ ( Max.max N 0 |> Int.toNat ) ⌉₊ + 1, fun n hn => _ ⟩ ⟩;
    refine' le_trans ( borelSeq_sub_pval_le ( F ( ev n ) ) N n ( by linarith ) _ ) _;
    · intro k hk₁ hk₂; refine' le_trans _ ( Nat.le_of_ceil_le ( by linarith : ⌈ ( B + 1 ) * 2 ^ ( max N 0 |> Int.toNat ) ⌉₊ ≤ n ) ) ;
      gcongr;
      · exact hBall n k ( by linarith [ le_max_left N 0, le_max_right N 0 ] );
      · norm_num;
      · grind;
    · gcongr;
      exact le_trans ( Finset.sum_le_sum fun x hx => hBall n x <| Finset.mem_Icc.mp hx |>.2 ) <| by norm_num;

omit hclus in
/-- **Realizability.**  Every continuous family governs some real sequence. -/
theorem GovC.exists (F : C(Y, ℚ⸨X⸩)) : ∃ a : ℕ → ℝ, GovC ev F a :=
  ⟨fun n => borelSeq (F (ev n)) n, fun N => borel_diag_bigOpow ev F N⟩

/-! ## Compatibility with `∼` -/

omit hclus [CompactSpace Y] in
theorem GovC.congr {F : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC ev F a) (hab : AsymEquiv a b) : GovC ev F b := by
  intro N
  have h_sum : BigOpow (fun n => (a n - pval (F (ev n)) N n) + (b n - a n)) (-(N + 1)) :=
    BigOpow.add (ha N) (negligible_iff_bigOpow.mp (AsymEquiv.symm hab) _)
  have : (fun n => b n - pval (F (ev n)) N n)
      = fun n => (a n - pval (F (ev n)) N n) + (b n - a n) := by
    funext n; ring
  rw [this]; exact h_sum

omit hclus [CompactSpace Y] in
theorem GovC.asymEquiv_of_eq {F : C(Y, ℚ⸨X⸩)} {a b : ℕ → ℝ}
    (ha : GovC ev F a) (hb : GovC ev F b) : AsymEquiv a b := by
  rw [AsymEquiv, negligible_iff_bigOpow]
  intro k
  obtain ⟨C₁, hC₁⟩ := ha (k - 1)
  obtain ⟨C₂, hC₂⟩ := hb (k - 1)
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with n hn₁ hn₂
  have hk : (-(k - 1 + 1) : ℤ) = -k := by ring
  rw [hk] at hn₁ hn₂
  rw [abs_le] at hn₁ hn₂
  rw [abs_le, add_mul]
  constructor <;> linarith [hn₁.1, hn₁.2, hn₂.1, hn₂.2]

/-! ## The isomorphism -/

omit hclus in
/-- **The general sequence space `S`.**  Real sequences governed by *some* continuous
family over the compactification `Y`. -/
noncomputable def govSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ F : C(Y, ℚ⸨X⸩), GovC ev F a}
  zero_mem' := ⟨0, GovC.zero ev⟩
  one_mem' := ⟨1, GovC.one ev⟩
  add_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, GovC.add ev hF hG⟩
  mul_mem' := fun {_ _} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F * G, GovC.mul ev hF hG⟩
  neg_mem' := fun {_} ⟨F, hF⟩ => ⟨-F, GovC.neg ev hF⟩

omit hclus in
/-- The continuous family governing a member of `S` (unique by `GovC.unique`). -/
noncomputable def govFamily (x : govSubring ev) : C(Y, ℚ⸨X⸩) :=
  Classical.choose x.2

omit hclus in
theorem govFamily_spec (x : govSubring ev) : GovC ev (govFamily ev x) x.1 :=
  Classical.choose_spec x.2

theorem govFamily_eq_iff {x : govSubring ev} {F : C(Y, ℚ⸨X⸩)} :
    govFamily ev x = F ↔ GovC ev F x.1 := by
  constructor
  · rintro rfl; exact govFamily_spec ev x
  · intro h; exact GovC.unique ev hclus (govFamily_spec ev x) h

/-- **The governing-family map `Φ` (general case).** -/
noncomputable def govPhi : govSubring ev →+* C(Y, ℚ⸨X⸩) where
  toFun := govFamily ev
  map_one' := (govFamily_eq_iff ev hclus).mpr (GovC.one ev)
  map_zero' := (govFamily_eq_iff ev hclus).mpr (GovC.zero ev)
  map_add' x y :=
    (govFamily_eq_iff ev hclus).mpr (GovC.add ev (govFamily_spec ev x) (govFamily_spec ev y))
  map_mul' x y :=
    (govFamily_eq_iff ev hclus).mpr (GovC.mul ev (govFamily_spec ev x) (govFamily_spec ev y))

@[simp] theorem govPhi_apply (x : govSubring ev) : govPhi ev hclus x = govFamily ev x := rfl

/-- **Realizability / surjectivity.** -/
theorem govPhi_surjective : Function.Surjective (govPhi ev hclus) := by
  intro F
  obtain ⟨a, ha⟩ := GovC.exists ev F
  exact ⟨⟨a, ⟨F, ha⟩⟩, (govFamily_eq_iff ev hclus).mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govPhi_eq_iff_asymEquiv (x y : govSubring ev) :
    govPhi ev hclus x = govPhi ev hclus y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govPhi_apply] at h
    have hx := govFamily_spec ev x
    have hy := govFamily_spec ev y
    rw [h] at hx
    exact GovC.asymEquiv_of_eq ev hx hy
  · intro h
    simp only [govPhi_apply]
    have hx := govFamily_spec ev x
    have hxy : GovC ev (govFamily ev x) y.1 := GovC.congr ev hx h
    exact GovC.unique ev hclus hxy (govFamily_spec ev y)

/-- **The general governing isomorphism over an arbitrary compactification (Section 8).**
For any compact Hausdorff space `Y` with an evaluation map `ev : ℕ → Y` whose image clusters
at every point, the ring `S/∼` of real sequences governed by continuous families over `Y`,
modulo asymptotic equivalence, is isomorphic to `C(Y, ℚ((t)))`.  This is the paper's claim
that the main theorem "goes through verbatim" for any compactification in the §8.2
hierarchy. -/
noncomputable def governingCompactIso :
    (govSubring ev ⧸ RingHom.ker (govPhi ev hclus)) ≃+* C(Y, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective (govPhi_surjective ev hclus)

end Abstract

/-! ## The profinite completion `Ẑ` as an instance (§8.1 / recovering the main theorem) -/

/-- **The naturals cluster at every point of `Ẑ`.**  This is the clustering hypothesis
of `governingCompactIso` verified for the profinite completion, combining the neighbourhood
basis of cylinders (`ZHat.exists_proj_subset`) with density of `ℕ`
(`ZHat.frequently_ofNat_proj`). -/
theorem clustering_ZHat : Clustering (ZHat.ofNat) := by
  intro r U hU
  obtain ⟨M, hM⟩ := ZHat.exists_proj_subset r hU
  have hfreq := ZHat.frequently_ofNat_proj r M
  refine hfreq.mono ?_
  intro n hn
  exact hM (by simpa using hn)

/-- **The main isomorphism theorem recovered over `Ẑ` from the abstract Section 8 theorem.**
`S/∼ ≅ C(Ẑ, ℚ((t)))`, obtained as the special case `ev = ZHat.ofNat` of
`governingCompactIso`.  This exhibits `RequestProject.QPCF.governingGenIso` as a single
instance of the general compactification isomorphism. -/
noncomputable def governingProfiniteIso :
    (govSubring (ZHat.ofNat) ⧸ RingHom.ker (govPhi (ZHat.ofNat) clustering_ZHat))
      ≃+* C(ZHat, ℚ⸨X⸩) :=
  governingCompactIso (ZHat.ofNat) clustering_ZHat

end Compactification
end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section8Beatty
   ###################################################################### -/
section
/-!
# Section 8.2 — the Beatty (irrational rotation) compactification as a concrete instance

Section 8.2 of the paper lists, inside the hierarchy of compactifications lying between the
profinite completion `Ẑ` and the Stone–Čech growth `βℕ ∖ ℤ⁺`, the **Beatty
compactifications** attached to the sequences `⌊nα⌋` for an irrational `α`: there the
governing family is indexed by a *compact group* (a circle/torus) rather than by residue
classes, and the paper asserts that "the isomorphism theorem holds at each level with the
same proof".

`RequestProject.QPCF.Section8` already isolates the exact abstract hypotheses this "same
proof" uses (compactness of the parameter space `Y`, and *clustering* of an evaluation map
`ev : ℕ → Y`) and proves the isomorphism `governingCompactIso` from them.  The profinite
case `Ẑ` is recorded there as an instance.

This file supplies the **Beatty instance**: the compact parameter space is the circle
`AddCircle (1 : ℝ)`, and the evaluation map is the irrational rotation orbit
`beattyEv α : n ↦ n • (α : AddCircle 1)`.  For irrational `α` this orbit **clusters at
every point** of the circle (`clustering_beatty`), so the whole machinery of Section 8
applies verbatim and we obtain the ring isomorphism

`governingBeattyIso : S(circle)/∼ ≅ C(AddCircle 1, ℚ((t)))`  (`governingBeattyIso`).

The clustering fact is exactly topological recurrence of the irrational rotation: the
forward orbit `{n • α}` accumulates at every point of the circle, which reduces to density
of the subgroup of integer multiples of `α` (Kronecker), i.e. `Irrational α`.

All results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF
namespace Compactification

open Filter Topology
open scoped LaurentSeries

/-- **The Beatty evaluation map.**  The irrational-rotation orbit `n ↦ n • α` on the circle
`AddCircle (1 : ℝ)`; this is the evaluation map underlying the Beatty compactification of
§8.2 (the compact *group* replacing the profinite `Ẑ`). -/
noncomputable def beattyEv (α : ℝ) : ℕ → AddCircle (1 : ℝ) := fun n => n • ((α : ℝ) : AddCircle (1 : ℝ))

/-- **Compact-group clustering (the §8.2 hierarchy of compact-group compactifications).**
For a compact additive topological group `G` and a topologically-generating element `g`
(the subgroup `ℤ • g` of integer multiples is dense), the forward orbit `n ↦ n • g` clusters
at every point of `G`.  Both the profinite case `Ẑ` and the Beatty circle are instances; it
is the abstract fact that a compact monothetic group is the orbit closure of a generator.
This is the clustering hypothesis of `governingCompactIso` for every compact-group
compactification in the hierarchy. -/
theorem clustering_of_dense_zmultiples {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (g : G)
    (hg : Dense ((AddSubgroup.zmultiples g : Set G))) :
    Clustering (fun n : ℕ => n • g) := by
  intro r U hU
  have hmem : r ∈ (AddSubgroup.zmultiples g).topologicalClosure := by
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]; exact hg r
  exact (mapClusterPt_iff_frequently.mp
    (mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.mpr hmem)) U hU

/-- **Density of the integer-multiple subgroup for an irrational angle.**  For irrational
`α`, the subgroup `ℤ • α` is dense in the circle `AddCircle (1 : ℝ)` (Kronecker). -/
theorem denseRange_zsmul_beatty {α : ℝ} (hα : Irrational α) :
    DenseRange (fun z : ℤ => z • ((α : ℝ) : AddCircle (1 : ℝ))) := by
  rw [AddCircle.denseRange_zsmul_coe_iff]
  simpa using hα

/-- **The Beatty orbit clusters at every point of the circle.**  For irrational `α`, the
forward orbit `n ↦ n • α` accumulates at every point of `AddCircle (1 : ℝ)`.  This is the
`Clustering` hypothesis of `governingCompactIso`, verified for the Beatty compactification;
it is topological recurrence of the irrational rotation, which follows from density of the
integer-multiple subgroup (`denseRange_zsmul_beatty`). -/
theorem clustering_beatty {α : ℝ} (hα : Irrational α) : Clustering (beattyEv α) :=
  clustering_of_dense_zmultiples ((α : ℝ) : AddCircle (1 : ℝ))
    (by rw [AddSubgroup.coe_zmultiples]; exact denseRange_zsmul_beatty hα)

/-- **The Beatty governing isomorphism (Section 8.2).**  For any irrational `α`, the ring of
real sequences governed by continuous families over the circle `AddCircle (1 : ℝ)` along the
Beatty orbit `n ↦ n • α`, modulo asymptotic equivalence, is isomorphic to
`C(AddCircle 1, ℚ((t)))`.  This is the Beatty instance of the general Section 8 theorem
`governingCompactIso`. -/
noncomputable def governingBeattyIso {α : ℝ} (hα : Irrational α) :
    (govSubring (beattyEv α) ⧸ RingHom.ker (govPhi (beattyEv α) (clustering_beatty hα)))
      ≃+* C(AddCircle (1 : ℝ), ℚ⸨X⸩) :=
  governingCompactIso (beattyEv α) (clustering_beatty hα)

end Compactification
end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Example12
   ###################################################################### -/
section
/-!
# Example 1.2 / 2.7: the real continued fraction of `xₙ = cos(1/n)`

The paper's Example 1.2 records the first partial quotients of `xₙ = cos(1/n)`:

* `PQ₀(xₙ) = 0` (since `xₙ ∈ (0,1)` for large `n`);
* `PQ₁(xₙ) = 1` for all sufficiently large `n`;
* `PQ₂(xₙ) = 2n² − 1` for all sufficiently large `n`.

(The paper further notes `PQ₃` is a quasi-polynomial of period `6`; we do not compute it
here.)  These are honest real-continued-fraction computations, verified `sorry`-free.  As a
byproduct, `PQ₂(cos(1/n)) → ∞`, giving another concrete unbounded partial-quotient column,
in the spirit of the Section 7 collective-unboundedness phenomenon.

The real Gauss iteration `realGaussIter` and real partial quotients `realPQ` are those of
`FormalStabilityI.lean`; `realGaussIter (m+1) x = (Int.fract (realGaussIter m x))⁻¹`.
-/

namespace QPCF

open Filter Topology Real

/-- The sequence `xₙ = cos(1/n)`. -/
noncomputable def cosSeq (n : ℕ) : ℝ := Real.cos (1 / (n : ℝ))

/-
For `n ≥ 1`, `cos(1/n) ∈ (1/2, 1)`.
-/
theorem cosSeq_mem_Ioo {n : ℕ} (hn : 1 ≤ n) : 1 / 2 < cosSeq n ∧ cosSeq n < 1 := by
  constructor <;> norm_num [ cosSeq ];
  · exact Real.cos_pi_div_three.symm ▸ Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ) ] );
  · nlinarith [ Real.sin_sq_add_cos_sq ( n : ℝ ) ⁻¹, Real.sin_pos_of_pos_of_lt_pi ( inv_pos.mpr ( by positivity : 0 < ( n : ℝ ) ) ) ( by linarith [ Real.pi_gt_three, inv_le_one_of_one_le₀ ( by norm_cast : ( 1 : ℝ ) ≤ n ) ] ) ]

/-
`PQ₀(cos(1/n)) = 0` for `n ≥ 1` (the value lies in `(0,1)`).
-/
theorem realPQ_zero_cos {n : ℕ} (hn : 1 ≤ n) : realPQ 0 (cosSeq n) = 0 := by
  unfold realPQ realGaussIter;
  convert Int.cast_zero;
  exact Int.floor_eq_zero_iff.mpr ⟨ by have := cosSeq_mem_Ioo hn; norm_num at *; linarith, by have := cosSeq_mem_Ioo hn; norm_num at *; linarith ⟩

/-
The first real Gauss iterate of `cos(1/n)` is `1/cos(1/n)` (for `n ≥ 1`).
-/
theorem realGaussIter_one_cos {n : ℕ} (hn : 1 ≤ n) :
    realGaussIter 1 (cosSeq n) = (cosSeq n)⁻¹ := by
  rw [ realGaussIter_succ_fract, Int.fract ];
  norm_num [ realGaussIter_zero, show ⌊cosSeq n⌋ = 0 from Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ show 0 ≤ cosSeq n from Real.cos_nonneg_of_mem_Icc ⟨ by rw [ le_div_iff₀ ( by positivity ) ] ; nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast ], by rw [ div_le_iff₀ ( by positivity ) ] ; nlinarith [ Real.pi_gt_three, show ( n : ℝ ) ≥ 1 by norm_cast ] ⟩ ], by norm_num; linarith [ show cosSeq n < 1 from by linarith [ show cosSeq n < 1 from by linarith [ cosSeq_mem_Ioo hn ] ] ] ⟩ ]

/-
`PQ₁(cos(1/n)) = 1` for all `n ≥ 1`.
-/
theorem realPQ_one_cos {n : ℕ} (hn : 1 ≤ n) : realPQ 1 (cosSeq n) = 1 := by
  norm_num [ realPQ, realGaussIter_one_cos hn ];
  norm_num [ Int.floor_eq_iff ];
  exact ⟨ by rw [ le_inv_comm₀ ] <;> norm_num <;> linarith [ cosSeq_mem_Ioo hn ], by rw [ inv_lt_comm₀ ] <;> norm_num <;> linarith [ cosSeq_mem_Ioo hn ] ⟩

/-
The second real Gauss iterate of `cos(1/n)` is `cos(1/n)/(1 − cos(1/n))` (for `n ≥ 1`).
-/
theorem realGaussIter_two_cos {n : ℕ} (hn : 1 ≤ n) :
    realGaussIter 2 (cosSeq n) = cosSeq n / (1 - cosSeq n) := by
  rw [ show realGaussIter 2 ( cosSeq n ) = ( Int.fract ( realGaussIter 1 ( cosSeq n ) ) ) ⁻¹ from ?_ ];
  · rw [ realGaussIter_one_cos hn, Int.fract ];
    rw [ show ⌊ ( cosSeq n ) ⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; nlinarith [ cosSeq_mem_Ioo hn, mul_inv_cancel₀ ( show ( cosSeq n ) ≠ 0 by linarith [ cosSeq_mem_Ioo hn ] ) ], by norm_num; nlinarith [ cosSeq_mem_Ioo hn, mul_inv_cancel₀ ( show ( cosSeq n ) ≠ 0 by linarith [ cosSeq_mem_Ioo hn ] ) ] ⟩ ] ; norm_num ; ring;
    rw [ inv_eq_iff_eq_inv ] ; norm_num ; ring;
    rw [ mul_inv_cancel₀ ( ne_of_gt ( show 0 < cosSeq n from by have := cosSeq_mem_Ioo hn; exact this.1.trans_le' <| by norm_num ) ) ];
  · convert realGaussIter_succ_fract 1 ( cosSeq n ) using 1

/-
Analytic core: eventually `2n² − 1 ≤ cos(1/n)/(1 − cos(1/n)) < 2n²`.
Uses `Real.cos_bound` (`|cos x − (1 − x²/2)| ≤ (5/96)|x|⁴`).
-/
theorem cos_gauss_two_bounds :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) ^ 2 - 1 ≤ cosSeq n / (1 - cosSeq n)
        ∧ cosSeq n / (1 - cosSeq n) < 2 * (n : ℝ) ^ 2) := by
  -- Let's choose any $n \geq 2$.
  have h_n_ge_2 : ∀ n : ℕ, 2 ≤ n → 2 * (n : ℝ) ^ 2 - 1 ≤ cosSeq n / (1 - cosSeq n) ∧ cosSeq n / (1 - cosSeq n) < 2 * (n : ℝ) ^ 2 := by
    intro n hn
    set u : ℝ := 1 / (n : ℝ)
    have hu : 0 < u := by
      positivity
    have hu2 : u ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le zero_lt_two <| mod_cast hn
    have hcos : 1 / 2 < Real.cos u ∧ Real.cos u < 1 := by
      exact ⟨ by rw [ ← Real.cos_pi_div_three ] ; exact Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by linarith [ Real.pi_gt_three ] ), by rw [ ← Real.cos_zero ] ; exact Real.cos_lt_cos_of_nonneg_of_le_pi ( by positivity ) ( by linarith [ Real.pi_gt_three ] ) ( by linarith [ Real.pi_gt_three ] ) ⟩
    have hcos_bound : Real.cos u ≥ 1 - u^2 / 2 ∧ Real.cos u ≤ 1 - u^2 / 2 + (5 / 96) * u^4 := by
      constructor;
      · exact Real.one_sub_sq_div_two_le_cos
      · have := @Real.cos_bound u;
        rw [ abs_of_nonneg hu.le ] at this ; linarith [ abs_le.mp ( this ( by linarith ) ) ];
    rw [ le_div_iff₀, div_lt_iff₀ ] <;> norm_num [ cosSeq ] at *;
    · simp +zetaDelta at *;
      constructor <;> nlinarith [ show ( n : ℝ ) ^ 2 ≥ 4 by norm_cast; nlinarith, inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ^ 2 ≠ 0 ), inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ^ 4 ≠ 0 ), pow_pos ( by positivity : 0 < ( n : ℝ ) ) 3, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 4 ];
    · grind +revert;
    · grind +revert;
  exact Filter.eventually_atTop.mpr ⟨ 2, h_n_ge_2 ⟩

/-
**`PQ₂(cos(1/n)) = 2n² − 1` for all sufficiently large `n`** (Example 1.2).
-/
theorem realPQ_two_cos_eq :
    ∀ᶠ n : ℕ in atTop, realPQ 2 (cosSeq n) = (2 * (n : ℝ) ^ 2 - 1 : ℝ) := by
  filter_upwards [ cos_gauss_two_bounds, Filter.eventually_ge_atTop 1 ] with n hn hn';
  rw [ realPQ, realGaussIter_two_cos hn' ];
  exact_mod_cast Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩

/-
The second partial quotient of `cos(1/n)` diverges: `|PQ₂(cos(1/n))| → ∞`.
-/
theorem realPQ_two_cos_tendsto_atTop :
    Tendsto (fun n => |realPQ 2 (cosSeq n)|) atTop atTop := by
  rw [ Filter.tendsto_atTop_atTop ];
  intro b
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ a ≥ i, 2 * (a : ℝ) ^ 2 - 1 ≥ b := by
    exact ⟨ ⌈b⌉₊ + 1, fun n hn => by nlinarith [ Nat.le_ceil b, show ( n : ℝ ) ≥ ⌈b⌉₊ + 1 by exact_mod_cast hn ] ⟩;
  obtain ⟨ j, hj ⟩ := Filter.eventually_atTop.mp ( realPQ_two_cos_eq );
  exact ⟨ Max.max i j, fun n hn => by rw [ hj n ( le_trans ( le_max_right _ _ ) hn ) ] ; exact le_trans ( hi n ( le_trans ( le_max_left _ _ ) hn ) ) ( le_abs_self _ ) ⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.GaussCategory
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7Quadrant
   ###################################################################### -/
section
/-!
# Theorem 7.1 as a "doubly infinite quadrant" statement

This file records the paper's headline application (Theorem 7.1 = Theorem 1.4, *collective
unboundedness*) in the concrete combinatorial form it is usually pictured in.

Arrange the partial quotients of the family `(aₙ)` in a table whose **rows** are indexed by
`n` (the sequence index) and whose **columns** are indexed by the depth `j` (the position of
the partial quotient inside the continued fraction of `aₙ`):

```
            j = 0     j = 1     j = 2   ...
  n = 1   PQ₀(a₁)   PQ₁(a₁)   PQ₂(a₁)  ...
  n = 2   PQ₀(a₂)   PQ₁(a₂)   PQ₂(a₂)  ...
  n = 3   PQ₀(a₃)   PQ₁(a₃)   PQ₂(a₃)  ...
   ...
```

The paper's assertion is that **any doubly infinite quadrant of this table has unbounded
entries**: fixing any lower-left corner `(N, J₀)` and looking at all rows `n ≥ N` and all
columns `j ≥ J₀`, the partial quotients `PQ_j(aₙ)` in that quadrant are unbounded.

This is *strictly weaker* than asking any individual row (a single number `aₙ`) to have
unbounded partial quotients — the classical, wide-open question for algebraic irrationals.
It is the "collective" statement, and it is exactly what the isomorphism machinery reaches:
because the governing series has **no terminating branch** (it is not a rational function of
`t`), its formal continued fraction accumulates non-constant polynomials beyond every fixed
depth (Lemma 5.2), and each such polynomial forces one column of the table to be unbounded
(Theorem 3.6(i)).

## Contents

* `doubly_infinite_quadrant_of_tendsto` — the general statement: if the real partial quotients
  of `(aₙ)` diverge in `n` at infinitely many depths, then every doubly infinite quadrant of
  the table has unbounded entries.  This is the honest core (it is `collective_unboundedness_of_tendsto`
  repackaged in quadrant form), built on a *satisfiable* hypothesis.
* `doubly_infinite_quadrant_ratPow` — the paper's concrete family `aₙ = ((n+1)/n)^α`,
  `α ∈ ℚ ∖ ℤ`.  The governing series `(1+t)^α` is irrational and has infinitely many pole
  depths (`ordered_pole_depths_infinite`); given the per-pole-depth real-stability input
  `hstab` (the residual analytic content isolated in `REMAINING_TO_VERIFY.md`), every doubly
  infinite quadrant of the `((n+1)/n)^α` table has unbounded partial quotients.

Both results are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology HahnSeries
open scoped LaurentSeries

/-- **Collective unboundedness, "doubly infinite quadrant" form (general).**

If, for a real sequence `(aₙ)`, there are **infinitely many depths `J`** at which the `J`-th
real partial quotient `|realPQ J (aₙ)|` diverges as `n → ∞`, then **every doubly infinite
quadrant** `{(n, j) : n ≥ N, j ≥ J₀}` of the partial-quotient table contains arbitrarily
large entries: for every threshold `M` there are a row `n ≥ N` and a column `j ≥ J₀` with
`M < |PQ_j(aₙ)|`.

This is the paper's Theorem 7.1 (collective unboundedness) stated in table form; it is a
direct repackaging of `collective_unboundedness_of_tendsto`. -/
theorem doubly_infinite_quadrant_of_tendsto (a : ℕ → ℝ)
    (hinf : {J : ℕ | Tendsto (fun n => |realPQ J (a n)|) atTop atTop}.Infinite)
    (N J₀ : ℕ) (M : ℝ) :
    ∃ n j : ℕ, N ≤ n ∧ J₀ ≤ j ∧ M < |realPQ j (a n)| := by
  -- The rows `n ≥ N` form an infinite set `S`.
  have hS : ({n : ℕ | N ≤ n}).Infinite := by simpa using Set.Ici_infinite N
  -- Collective unboundedness on `S`: infinitely many columns are unbounded over rows `n ≥ N`.
  have hcol := collective_unboundedness_of_tendsto a hinf {n : ℕ | N ≤ n} hS
  -- Pick a column `j > J₀` that is unbounded over those rows.
  obtain ⟨j, hjmem, hjgt⟩ := hcol.exists_gt J₀
  -- At that column, some row `n ≥ N` exceeds the threshold `M`.
  obtain ⟨n, hnN, hMn⟩ := hjmem M
  exact ⟨n, j, hnN, hjgt.le, hMn⟩

/-- **Collective unboundedness, "doubly infinite quadrant" form for `aₙ = ((n+1)/n)^α`.**

Let `α ∈ ℚ ∖ ℤ` (`hα : α.den ≠ 1`).  The governing series `(1+t)^α` is irrational
(`oneAddPow_not_isRat`) and has infinitely many pole depths
(`ordered_pole_depths_infinite`).  Given the per-pole-depth real-stability input `hstab` —
at every pole depth `J` the real partial quotient `|PQ_J(aₙ)|` diverges in `n` — **every
doubly infinite quadrant** of the partial-quotient table of the family `((n+1)/n)^α` has
unbounded entries.

The `hstab` hypothesis is the sole remaining analytic content (the ordered-floor analog of
Theorem 3.6(i) per residue class at the pole depths); the "infinitely many depths" and
"positive leading coefficient / non-degeneracy" inputs are already discharged
(`ordered_pole_depths_infinite`, `pval_ofractG_mem_Ioo`). -/
theorem doubly_infinite_quadrant_ratPow (α : ℚ) (hα : α.den ≠ 1)
    (hstab : ∀ J : ℕ, (ogaussG^[J] (oneAddPow α)).order < 0 →
        Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop)
    (N J₀ : ℕ) (M : ℝ) :
    ∃ n j : ℕ, N ≤ n ∧ J₀ ≤ j ∧ M < |realPQ j (ratPowSeq α n)| := by
  -- The pole depths are infinite and each is a diverging column.
  have hinf : {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq α n)|) atTop atTop}.Infinite := by
    apply Set.Infinite.mono (s := {J : ℕ | (ogaussG^[J] (oneAddPow α)).order < 0})
    · intro J hJ; exact hstab J hJ
    · exact ordered_pole_depths_infinite (oneAddPow_not_isRat hα)
  exact doubly_infinite_quadrant_of_tendsto (ratPowSeq α) hinf N J₀ M

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7FirstDepth
   ###################################################################### -/
section
/-!
# An unconditional column of collective unboundedness for `aₙ = ((n+1)/n)^α`

`RequestProject.QPCF.Section7Quadrant` states the paper's Theorem 7.1 in "doubly infinite
quadrant" form; the concrete family `aₙ = ((n+1)/n)^α` version there still rests on the
per-pole-depth real-stability input `hstab`.

This file discharges, **unconditionally and `sorry`-free**, the *simplest* pole depth, thereby
showing the collective-unboundedness phenomenon genuinely occurs for `((n+1)/n)^α` and that the
residual hypothesis is not vacuous.  Concretely:

* for `α > 0`, `aₙ = (1+1/n)^α ∈ (1, 2)` for large `n` and `aₙ - 1 → 0⁺`, so the first real
  complete quotient `1/(aₙ - 1) → +∞` and hence `PQ₁(aₙ) → ∞`;
* for `α < 0`, `aₙ ∈ (0, 1)` with `aₙ → 1⁻`, so `1/aₙ → 1⁺` (giving `PQ₁ = 1`), and the second
  complete quotient `aₙ/(1 - aₙ) → +∞`, hence `PQ₂(aₙ) → ∞`.

In either case some fixed column `d ∈ {1, 2}` of the partial-quotient table diverges as
`n → ∞`, so that column is unbounded over **every** infinite set of rows.  This is a genuine
(if modest) unconditional instance of Theorem 7.1's conclusion: at least one depth at which the
family has collectively unbounded partial quotients.
-/

namespace QPCF

open Filter Topology

/-- `aₙ = ((n+1)/n)^α → 1` as `n → ∞`. -/
theorem ratPowSeq_tendsto_one (α : ℚ) :
    Tendsto (ratPowSeq α) atTop (nhds 1) := by
  -- Show that $(n+1)/n$ tends to $1$ as $n$ tends to infinity.
  have h_frac : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
    norm_num [ add_div ];
    exact le_trans ( Filter.Tendsto.add ( tendsto_const_nhds.congr' ( by filter_upwards [ Filter.eventually_ne_atTop 0 ] with n hn; aesop ) ) ( tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop ) ) ( by norm_num );
  simpa using h_frac.rpow_const ( Or.inl <| by norm_num )

/-- For `n ≥ 1`, `aₙ = ((n+1)/n)^α > 1` when `α > 0`. -/
theorem one_lt_ratPowSeq (α : ℚ) (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 < ratPowSeq α n := by
  exact Real.one_lt_rpow ( by rw [ lt_div_iff₀ ] <;> norm_cast ; linarith ) ( by positivity )

/-- For `n ≥ 1`, `0 < aₙ = ((n+1)/n)^α < 1` when `α < 0`. -/
theorem ratPowSeq_lt_one (α : ℚ) (hα : α < 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < ratPowSeq α n ∧ ratPowSeq α n < 1 := by
  unfold QPCF.ratPowSeq;
  exact ⟨ by positivity, by simpa using Real.rpow_lt_rpow_of_exponent_lt ( by rw [ lt_div_iff₀ ] <;> norm_cast ; linarith ) ( show ( α : ℝ ) < 0 by exact_mod_cast hα ) ⟩

/-
**First-depth divergence (`α > 0`).**  For `α > 0` the first real partial quotient of
`aₙ = ((n+1)/n)^α` diverges: `|PQ₁(aₙ)| → ∞`.
-/
theorem realPQ_one_ratPow_tendsto_atTop (α : ℚ) (hα : 0 < α) :
    Tendsto (fun n => |realPQ 1 (ratPowSeq α n)|) atTop atTop := by
  -- By definition of `realGaussIter`, we have `realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹`.
  have h_gauss_iter : ∀ n ≥ 1, realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹ := by
    -- By definition of `realGaussIter`, we have `realGaussIter (0 + 1) x = (Int.fract (realGaussIter 0 x))⁻¹`.
    intro n hn
    apply QPCF.realGaussIter_succ_fract 0 (ratPowSeq α n) |> Eq.trans <| by simp [QPCF.realGaussIter_zero];
  -- Since $a_n \to 1$, we have $\text{Int.fract}(a_n) \to 0$.
  have h_fract_zero : Filter.Tendsto (fun n => Int.fract (ratPowSeq α n)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    have h_fract_zero : Filter.Tendsto (fun n => ratPowSeq α n - 1) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [ tendsto_nhdsWithin_iff ];
      exact ⟨ by simpa using QPCF.ratPowSeq_tendsto_one α |> Filter.Tendsto.sub_const <| 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => by simpa using QPCF.one_lt_ratPowSeq α hα hn ⟩ ⟩;
    have h_fract_eq : ∀ᶠ n in Filter.atTop, Int.fract (ratPowSeq α n) = ratPowSeq α n - 1 := by
      have h_eventually : ∀ᶠ n in Filter.atTop, 1 ≤ ratPowSeq α n ∧ ratPowSeq α n < 2 := by
        have h_eventually : ∀ᶠ n in Filter.atTop, 1 < ratPowSeq α n ∧ ratPowSeq α n < 2 := by
          have h_eventually : ∀ᶠ n in Filter.atTop, 1 < ratPowSeq α n := by
            exact Filter.eventually_atTop.mpr ⟨ 1, fun n hn => one_lt_ratPowSeq α hα hn ⟩;
          exact h_eventually.and ( QPCF.ratPowSeq_tendsto_one α |> fun h => h.eventually ( gt_mem_nhds <| by norm_num ) );
        exact h_eventually.mono fun n hn => ⟨ hn.1.le, hn.2 ⟩
      filter_upwards [ h_eventually ] with n hn using by norm_num [ show ⌊ratPowSeq α n⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩, Int.fract ] ;
    rwa [ Filter.tendsto_congr' h_fract_eq ];
  -- Therefore, $\text{realGaussIter 1 (ratPowSeq α n)} \to \infty$.
  have h_gauss_iter_inf : Filter.Tendsto (fun n => realGaussIter 1 (ratPowSeq α n)) Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_ge_atTop 1 ] with n hn; aesop ) ( Filter.Tendsto.inv_tendsto_nhdsGT_zero h_fract_zero );
  convert QPCF.tendsto_abs_floor_atTop _;
  exact Filter.tendsto_abs_atTop_atTop.comp h_gauss_iter_inf

/-
**Second-depth divergence (`α < 0`).**  For `α < 0` the second real partial quotient of
`aₙ = ((n+1)/n)^α` diverges: `|PQ₂(aₙ)| → ∞`.
-/
theorem realPQ_two_ratPow_tendsto_atTop (α : ℚ) (hα : α < 0) :
    Tendsto (fun n => |realPQ 2 (ratPowSeq α n)|) atTop atTop := by
  -- By definition of $ratPowSeq$, we know that $0 < ratPowSeq α n < 1$ for all $n \geq 1$.
  have h_ratPowSeq_bounds : ∀ n ≥ 1, 0 < ratPowSeq α n ∧ ratPowSeq α n < 1 := by
    intros n hn
    apply QPCF.ratPowSeq_lt_one α hα hn;
  -- From `h_ratPowSeq_bounds`, we get `realGaussIter 2 (ratPowSeq α n) = ((ratPowSeq α n)⁻¹ - 1)⁻¹` eventually.
  have h_realGaussIter2 : ∀ᶠ n in Filter.atTop, realGaussIter 2 (ratPowSeq α n) = ((ratPowSeq α n)⁻¹ - 1)⁻¹ := by
    -- By definition of `realGaussIter`, we have `realGaussIter 1 (ratPowSeq α n) = (Int.fract (ratPowSeq α n))⁻¹`.
    have h_realGaussIter1 : ∀ n ≥ 1, realGaussIter 1 (ratPowSeq α n) = (ratPowSeq α n)⁻¹ := by
      intro n hn; rw [ QPCF.realGaussIter_succ_fract ] ; norm_num [ Int.fract_eq_iff, h_ratPowSeq_bounds n hn ] ;
      linarith [ h_ratPowSeq_bounds n hn ];
    have h_realGaussIter2 : ∀ᶠ n in atTop, 1 ≤ (ratPowSeq α n)⁻¹ ∧ (ratPowSeq α n)⁻¹ < 2 := by
      have h_inv : Filter.Tendsto (fun n => (ratPowSeq α n)⁻¹) Filter.atTop (nhds 1) := by
        convert Filter.Tendsto.inv₀ ( QPCF.ratPowSeq_tendsto_one α ) _ using 1 <;> norm_num;
      filter_upwards [ h_inv.eventually ( gt_mem_nhds <| show 1 < 2 by norm_num ), Filter.eventually_ge_atTop 1 ] with n hn hn' using ⟨ by nlinarith [ h_ratPowSeq_bounds n hn', inv_mul_cancel₀ ( ne_of_gt <| h_ratPowSeq_bounds n hn' |>.1 ) ], hn ⟩;
    filter_upwards [ h_realGaussIter2, Filter.eventually_ge_atTop 1 ] with n hn hn';
    convert realGaussIter_succ_fract 1 ( ratPowSeq α n ) using 1;
    rw [ h_realGaussIter1 n hn', Int.fract ];
    norm_num [ show ⌊ ( ratPowSeq α n ) ⁻¹⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩ ];
  -- From `h_ratPowSeq_bounds`, we get `((ratPowSeq α n)⁻¹ - 1)⁻¹ → ∞`.
  have h_inv_tendsto : Filter.Tendsto (fun n => ((ratPowSeq α n)⁻¹ - 1)⁻¹) Filter.atTop Filter.atTop := by
    refine' Filter.Tendsto.inv_tendsto_nhdsGT_zero _;
    rw [ tendsto_nhdsWithin_iff ];
    exact ⟨ by simpa using Filter.Tendsto.sub_const ( Filter.Tendsto.inv₀ ( QPCF.ratPowSeq_tendsto_one α ) ( by norm_num ) ) 1, Filter.eventually_atTop.mpr ⟨ 1, fun n hn => by simpa using inv_strictAnti₀ ( h_ratPowSeq_bounds n hn |>.1 ) ( h_ratPowSeq_bounds n hn |>.2 ) ⟩ ⟩;
  -- From `h_realGaussIter2` and `h_inv_tendsto`, we get `realGaussIter 2 (ratPowSeq α n) → ∞`.
  have h_realGaussIter2_tendsto : Filter.Tendsto (fun n => realGaussIter 2 (ratPowSeq α n)) Filter.atTop Filter.atTop := by
    rwa [ Filter.tendsto_congr' h_realGaussIter2 ];
  exact QPCF.tendsto_abs_floor_atTop ( tendsto_abs_atTop_atTop.comp h_realGaussIter2_tendsto )

/-- **Unconditional column of collective unboundedness.**  For any non-integer rational `α`
(`hα : α.den ≠ 1`, hence `α ≠ 0`) there is a fixed depth `d ∈ {1, 2}` at which the real
partial quotient of `aₙ = ((n+1)/n)^α` diverges as `n → ∞`. -/
theorem exists_depth_ratPow_tendsto_atTop (α : ℚ) (hα : α.den ≠ 1) :
    ∃ d : ℕ, Tendsto (fun n => |realPQ d (ratPowSeq α n)|) atTop atTop := by
  have hα0 : α ≠ 0 := by
    rintro rfl; simp at hα
  rcases lt_or_gt_of_ne hα0 with h | h
  · exact ⟨2, realPQ_two_ratPow_tendsto_atTop α h⟩
  · exact ⟨1, realPQ_one_ratPow_tendsto_atTop α h⟩

/-- **Unconditional instance of collective unboundedness at one depth.**  For any non-integer
rational `α` there is a depth `d` such that, for **every** infinite set of rows `S ⊆ ℕ`, the
partial quotients `{PQ_d(aₙ) : n ∈ S}` are unbounded.  This is a fully unconditional,
`sorry`-free special case of Theorem 7.1's conclusion for `aₙ = ((n+1)/n)^α`. -/
theorem exists_depth_ratPow_unbounded_on_infinite (α : ℚ) (hα : α.den ≠ 1)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ d : ℕ, ∀ M : ℝ, ∃ n ∈ S, M < |realPQ d (ratPowSeq α n)| := by
  obtain ⟨d, hd⟩ := exists_depth_ratPow_tendsto_atTop α hα
  refine ⟨d, fun M => ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, M < |realPQ d (ratPowSeq α n)| :=
    hd.eventually (eventually_gt_atTop M)
  obtain ⟨n, hnS, hMn⟩ := ((frequently_atTop_of_infinite hS).and_eventually hev).exists
  exact ⟨n, hnS, hMn⟩

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section7Half
   ###################################################################### -/
section
/-!
# Theorem 7.1 for `α = 1/2`, fully unconditional

For `α = 1/2` the sequence `aₙ = ((n+1)/n)^{1/2} = √(1 + 1/n)` is a *quadratic* irrational,
and its real continued fraction can be computed in closed form.  Writing `s = √(1+1/n)`
(so `s² = 1 + 1/n`, `1 < s < 2`), the real Gauss map `g(x) = 1/{x}` sends

* `a = s`  ↦  `g(a) = n(s+1)`  (since `⌊a⌋ = 1`, `1/(s-1) = (s+1)/(s²-1) = n(s+1)`);
* `P := n(s+1)`  ↦  `g(P) = s+1`  (since `⌊P⌋ = 2n`);
* `Q := s+1`  ↦  `g(Q) = n(s+1) = P`  (since `⌊Q⌋ = 2`).

Thus from depth `1` onward the Gauss iteration cycles with period `2` between `P` and `Q`:
`G^{2j+1}(aₙ) = n(s+1)` and `G^{2j+2}(aₙ) = s+1` for every `j ≥ 0` and every `n ≥ 1`.  In
particular the **odd** partial quotients are all `2n`:

  `PQ_{2j+1}(aₙ) = 2n`  for all `j ≥ 0`, `n ≥ 1`,

which diverges as `n → ∞`.  Hence there are infinitely many depths (all odd ones) at which
`|PQ_J(aₙ)| → ∞`, and Theorem 7.1 (collective unboundedness) holds **unconditionally** for
`α = 1/2` via `collective_unboundedness_of_tendsto`.

This is a genuine unconditional instance of the paper's Theorem 1.4 / 7.1 for the concrete
family `aₙ = √((n+1)/n)`, obtained by an explicit (quadratic-irrational) continued-fraction
computation rather than the general per-residue analytic machinery.
-/

namespace QPCF

open Filter Topology Real

/-- The value `s = √(1 + 1/n)`. -/
noncomputable def sqrtVal (n : ℕ) : ℝ := Real.sqrt (1 + 1 / (n : ℝ))

/-
`s² = 1 + 1/n` for `n ≥ 1`.
-/
theorem sqrtVal_sq {n : ℕ} (hn : 1 ≤ n) : (sqrtVal n) ^ 2 = 1 + 1 / (n : ℝ) := by
  exact Real.sq_sqrt <| by positivity;

/-
`1 < s < 1 + 1/(2n)` for `n ≥ 1`; in particular `1 < s < 2`.
-/
theorem sqrtVal_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 < sqrtVal n ∧ sqrtVal n < 1 + 1 / (2 * (n : ℝ)) := by
  unfold sqrtVal;
  exact ⟨ Real.lt_sqrt_of_sq_lt ( by norm_num; positivity ), by rw [ Real.sqrt_lt' ( by positivity ) ] ; ring_nf; nlinarith [ inv_mul_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ), inv_pos.2 ( by positivity : 0 < ( n : ℝ ) ), ( by norm_cast : ( 1 : ℝ ) ≤ n ) ] ⟩

/-
`aₙ = ((n+1)/n)^{1/2} = √(1 + 1/n)`.
-/
theorem ratPowSeq_half_eq {n : ℕ} (hn : 1 ≤ n) :
    ratPowSeq (1 / 2) n = sqrtVal n := by
  unfold QPCF.ratPowSeq QPCF.sqrtVal; norm_num; ring;
  rw [ ← Real.sqrt_eq_rpow, mul_inv_cancel₀ ( by positivity ) ]

/-
The first real Gauss iterate: `G(aₙ) = n(s+1)` for `n ≥ 1`.
-/
theorem realGaussIter_one_half {n : ℕ} (hn : 1 ≤ n) :
    realGaussIter 1 (ratPowSeq (1 / 2) n) = (n : ℝ) * (sqrtVal n + 1) := by
  convert realGaussIter_succ_fract 0 ( ratPowSeq ( 1 / 2 ) n ) using 1 ; norm_num [ ratPowSeq_half_eq hn ];
  rw [ Int.fract ];
  rw [ show ⌊sqrtVal n⌋ = 1 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ sqrtVal_bounds hn ], by norm_num; linarith [ sqrtVal_bounds hn, show ( 1 : ℝ ) / ( 2 * n ) ≤ 1 by rw [ div_le_iff₀ ] <;> norm_cast <;> linarith ] ⟩ ] ; norm_num ; ring;
  exact eq_inv_of_mul_eq_one_right ( by nlinarith [ sqrtVal_sq hn, show ( n : ℝ ) ≥ 1 by norm_cast, mul_div_cancel₀ ( 1 : ℝ ) ( by positivity : ( n : ℝ ) ≠ 0 ) ] )

/-
The period-2 cycle of the real Gauss map from depth 1 on: for every `j`,
`G^{2j+1}(aₙ) = n(s+1)` and `G^{2j+2}(aₙ) = s+1`.
-/
theorem gauss_cycle_half {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    realGaussIter (2 * j + 1) (ratPowSeq (1 / 2) n) = (n : ℝ) * (sqrtVal n + 1) ∧
      realGaussIter (2 * j + 2) (ratPowSeq (1 / 2) n) = sqrtVal n + 1 := by
  induction' j with j ih;
  · constructor;
    · convert realGaussIter_one_half hn using 1;
    · rw [ realGaussIter_succ_fract ];
      rw [ realGaussIter_one_half hn ];
      rw [ Int.fract ];
      rw [ show ⌊ ( n : ℝ ) * ( sqrtVal n + 1 ) ⌋ = 2 * n by
            rw [ Int.floor_eq_iff ] ; norm_num ; constructor <;> nlinarith [ show ( n : ℝ ) ≥ 1 by norm_cast, sqrtVal_bounds hn, show ( sqrtVal n : ℝ ) ^ 2 = 1 + 1 / ( n : ℝ ) by exact_mod_cast sqrtVal_sq hn, one_div_mul_cancel ( by positivity : ( n : ℝ ) ≠ 0 ) ] ; ] ; ring;
      rw [ inv_eq_of_mul_eq_one_right ] ; ring;
      rw [ show sqrtVal n ^ 2 = 1 + 1 / ( n : ℝ ) by exact sqrtVal_sq hn ] ; norm_num ; ring;
      exact mul_inv_cancel₀ ( by positivity );
  · have h_gauss_step : ∀ x : ℝ, 1 < x → realGaussIter 1 x = (Int.fract x)⁻¹ := by
      intros x hx
      simp [realGaussIter, realGauss_gauss_eq];
    have h_step : realGaussIter 1 (n * (sqrtVal n + 1)) = sqrtVal n + 1 ∧ realGaussIter 1 (sqrtVal n + 1) = n * (sqrtVal n + 1) := by
      constructor <;> rw [ h_gauss_step ];
      · -- Let's simplify the expression for the fractional part.
        have h_frac : Int.fract (n * (sqrtVal n + 1)) = n * (sqrtVal n + 1) - n * 2 := by
          rw [ Int.fract_eq_iff ];
          exact ⟨ by nlinarith only [ show ( n : ℝ ) ≥ 1 by norm_cast, show ( sqrtVal n : ℝ ) ≥ 1 by exact Real.le_sqrt_of_sq_le ( by linarith [ show ( 1 : ℝ ) / n ≥ 0 by positivity ] ) ], by nlinarith only [ show ( n : ℝ ) ≥ 1 by norm_cast, show ( sqrtVal n : ℝ ) < 1 + 1 / ( 2 * ( n : ℝ ) ) by exact sqrtVal_bounds hn |>.2, one_div_mul_cancel ( by positivity : ( 2 * ( n : ℝ ) ) ≠ 0 ) ], ⟨ n * 2, by push_cast; ring ⟩ ⟩;
        rw [ h_frac ];
        refine inv_eq_of_mul_eq_one_left ?_;
        have hs : ( sqrtVal n : ℝ ) ^ 2 = 1 + 1 / ( n : ℝ ) := by exact_mod_cast sqrtVal_sq hn;
        have hn0 : ( n : ℝ ) ≠ 0 := by positivity;
        have key : ( n : ℝ ) * ( sqrtVal n ) ^ 2 = ( n : ℝ ) + 1 := by rw [ hs ] ; field_simp;
        linear_combination key;
      · exact one_lt_mul_of_le_of_lt ( by norm_cast ) ( by linarith [ show 0 < sqrtVal n from Real.sqrt_pos.mpr ( by positivity ) ] );
      · rw [ Int.fract ];
        rw [ show ⌊sqrtVal n + 1⌋ = 2 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ sqrtVal_bounds hn ], by norm_num; linarith [ sqrtVal_bounds hn, show ( 1 : ℝ ) / ( 2 * n ) ≤ 1 / 2 by rw [ div_le_div_iff₀ ] <;> norm_cast <;> linarith ] ⟩ ] ; norm_num;
        rw [ inv_eq_of_mul_eq_one_right ] ; ring;
        rw [ sqrtVal_sq ] <;> ring ; norm_num [ show n ≠ 0 by linarith ];
        linarith;
      · exact lt_add_of_pos_left _ ( Real.sqrt_pos.mpr ( by positivity ) );
    simp_all +decide [ Nat.mul_succ, realGaussIter_succ_fract ]

/-
**Odd partial quotients are `2n`.**  `PQ_{2j+1}(aₙ) = 2n` for all `j ≥ 0`, `n ≥ 1`.
-/
theorem realPQ_odd_half {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    realPQ (2 * j + 1) (ratPowSeq (1 / 2) n) = (2 * n : ℝ) := by
  -- By definition of `realGaussIter`, we know that `realGaussIter (2 * j + 1) (ratPowSeq (1 / 2) n)` is equal to `n * (sqrtVal n + 1)`.
  have h_realGaussIter : realGaussIter (2 * j + 1) (ratPowSeq (1 / 2) n) = n * (sqrtVal n + 1) := by
    exact gauss_cycle_half hn j |>.1;
  unfold realPQ;
  rw [ h_realGaussIter ];
  rw_mod_cast [ Int.floor_eq_iff ];
  constructor <;> norm_num <;> nlinarith [ show ( n : ℝ ) ≥ 1 by norm_cast, sqrtVal_bounds hn, mul_div_cancel₀ ( 1 : ℝ ) ( by positivity : ( 2 * n : ℝ ) ≠ 0 ) ]

/-
Every odd depth diverges: `|PQ_{2j+1}(aₙ)| → ∞`.
-/
theorem realPQ_odd_half_tendsto (j : ℕ) :
    Tendsto (fun n => |realPQ (2 * j + 1) (ratPowSeq (1 / 2) n)|) atTop atTop := by
  refine' Filter.tendsto_atTop_atTop.mpr fun x => _;
  exact ⟨ ⌈x⌉₊ + 1, fun n hn => by rw [ realPQ_odd_half ( by linarith ) j ] ; rw [ abs_of_nonneg ] <;> linarith [ Nat.le_ceil x, show ( n : ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩

/-
The set of depths at which `|PQ_J(aₙ)|` diverges is infinite (it contains all odd depths).
-/
theorem half_diverging_depths_infinite :
    {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq (1 / 2) n)|) atTop atTop}.Infinite := by
  exact Set.infinite_of_injective_forall_mem ( fun x y hxy => by simpa using hxy ) fun j => realPQ_odd_half_tendsto j

/-- **Theorem 7.1 (collective unboundedness) for `α = 1/2`, unconditional.**
For every infinite set of rows `S ⊆ ℕ`, there are infinitely many depths `J` at which
`{PQ_J(√((n+1)/n)) : n ∈ S}` is unbounded. -/
theorem collective_unboundedness_half (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq (1 / 2) n)|}.Infinite :=
  collective_unboundedness_of_tendsto (ratPowSeq (1 / 2)) half_diverging_depths_infinite S hS

/-! ## The case `α = -1/2`

For `α = -1/2`, `aₙ = ((n+1)/n)^{-1/2} = 1/√(1+1/n) = 1/s ∈ (0,1)`, so `PQ₀ = 0` and the
first Gauss step gives `g(1/s) = s`.  Hence the whole continued fraction is that of `α = 1/2`
shifted by one depth: `G^{k+1}(a^{(-1/2)}_n) = G^{k}(a^{(1/2)}_n)`.  The diverging odd depths of
`α = 1/2` therefore become the **even** depths `2j+2` for `α = -1/2`, at which `PQ = 2n → ∞`.
-/

/-
`aₙ = ((n+1)/n)^{-1/2} = 1/√(1+1/n)`.
-/
theorem ratPowSeq_neghalf_eq {n : ℕ} (hn : 1 ≤ n) :
    ratPowSeq (-1 / 2) n = (sqrtVal n)⁻¹ := by
  unfold ratPowSeq; norm_num [ sqrtVal ] ; ring;
  rw [ Real.sqrt_eq_rpow, ← Real.rpow_neg ] <;> norm_num [ show n ≠ 0 by linarith ];
  positivity

/-
One Gauss step sends the `α = -1/2` value to the `α = 1/2` value: `g(1/s) = s`.
-/
theorem realGaussIter_one_neghalf {n : ℕ} (hn : 1 ≤ n) :
    realGauss.gauss (ratPowSeq (-1 / 2) n) = ratPowSeq (1 / 2) n := by
  -- By definition of $ratPowSeq$, we know that $ratPowSeq (-1/2) n = (sqrtVal n)⁻¹$ and $ratPowSeq (1/2) n = sqrtVal n$.
  have h_ratPowSeq_neghalf : ratPowSeq (-1 / 2) n = (sqrtVal n)⁻¹ :=
    ratPowSeq_neghalf_eq hn
  have h_ratPowSeq_half : ratPowSeq (1 / 2) n = sqrtVal n :=
    ratPowSeq_half_eq hn
  rw [ h_ratPowSeq_neghalf, h_ratPowSeq_half, realGauss_gauss_eq ];
  rw [ Int.fract ];
  rw [ show ⌊ ( sqrtVal n ) ⁻¹⌋ = 0 by exact Int.floor_eq_zero_iff.mpr ⟨ by exact inv_nonneg.mpr <| Real.sqrt_nonneg _, by exact inv_lt_one_of_one_lt₀ <| by exact Real.lt_sqrt_of_sq_lt <| by norm_num; linarith [ show ( n : ℝ ) ≥ 1 by norm_cast ] ⟩ ] ; norm_num

/-
The `α = -1/2` continued fraction is the `α = 1/2` one shifted by one depth.
-/
theorem realGaussIter_shift_neghalf {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    realGaussIter (k + 1) (ratPowSeq (-1 / 2) n) = realGaussIter k (ratPowSeq (1 / 2) n) := by
  exact Eq.symm ( by rw [ show ratPowSeq ( 1 / 2 ) n = realGauss.gauss ( ratPowSeq ( -1 / 2 ) n ) by rw [ ← realGaussIter_one_neghalf hn ] ] ; rfl )

/-
**Even partial quotients (`≥ 2`) are `2n`** for `α = -1/2`: `PQ_{2j+2}(aₙ) = 2n`.
-/
theorem realPQ_even_neghalf {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    realPQ (2 * j + 2) (ratPowSeq (-1 / 2) n) = (2 * n : ℝ) := by
  convert realPQ_odd_half hn j using 1;
  convert congr_arg ( fun x : ℝ => ⌊x⌋ ) ( realGaussIter_shift_neghalf hn ( 2 * j + 1 ) ) using 1;
  unfold realPQ; aesop;

/-
Every even depth `≥ 2` diverges for `α = -1/2`: `|PQ_{2j+2}(aₙ)| → ∞`.
-/
theorem realPQ_even_neghalf_tendsto (j : ℕ) :
    Tendsto (fun n => |realPQ (2 * j + 2) (ratPowSeq (-1 / 2) n)|) atTop atTop := by
  refine' Filter.tendsto_atTop_atTop.mpr fun x => _;
  exact ⟨ ⌈x⌉₊ + 1, fun n hn => by rw [ realPQ_even_neghalf ( by linarith ) j ] ; rw [ abs_of_nonneg ] <;> linarith [ Nat.le_ceil x, show ( n :ℝ ) ≥ ⌈x⌉₊ + 1 by exact_mod_cast hn ] ⟩

/-
The set of diverging depths for `α = -1/2` is infinite (contains all even depths `≥ 2`).
-/
theorem neghalf_diverging_depths_infinite :
    {J : ℕ | Tendsto (fun n => |realPQ J (ratPowSeq (-1 / 2) n)|) atTop atTop}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_;
  exact fun n => ⟨ 2 * n + 2, realPQ_even_neghalf_tendsto n, by linarith ⟩

/-- **Theorem 7.1 (collective unboundedness) for `α = -1/2`, unconditional.** -/
theorem collective_unboundedness_neghalf (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq (-1 / 2) n)|}.Infinite :=
  collective_unboundedness_of_tendsto (ratPowSeq (-1 / 2)) neghalf_diverging_depths_infinite S hS

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.ContinuousMapGauss
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.Example95
   ###################################################################### -/
section
/-!
# The Gauss structure `C(Ẑ, Q((t)))` (Example 9.5)

This file assembles **Example 9.5**: the Gauss structure on the ring of continuous
functions from the profinite completion `Ẑ` of `ℤ` to the field of formal Laurent series
`Q((t))`, with integer subring `C(Ẑ, Q[t⁻¹])` and floor/Gauss map defined pointwise.

* `Zhat` — a model of the profinite completion `Ẑ`, realized (via the Chinese Remainder
  Theorem `Ẑ ≅ ∏_p ℤ_p`) as the product `∏_p ℤ_[p]` of the `p`-adic integers.  It is a
  compact, totally disconnected topological commutative ring.
* `laurentFloor_continuous` — the polynomial-part floor on `Q((t))` is continuous in the
  `t`-adic topology (it is locally constant: `⌊f⌋` depends only on the coefficients of
  exponent `≤ 0`, which are unchanged by high-valuation perturbations).
* `czHatGauss` — **Example 9.5**: the pointwise Gauss structure on `C(Ẑ, Q((t)))`,
  obtained from the generic construction `continuousMapGauss`.
-/

namespace QPCF

open LaurentSeries HahnSeries WithZero Filter Topology
open scoped WithZero

/-- The prime `p` underlying `p : Nat.Primes` is prime. -/
instance zhatFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

/-- A model of the profinite completion `Ẑ = lim Z/M!Z`, realized via the Chinese
Remainder Theorem isomorphism `Ẑ ≅ ∏_p ℤ_p` as the product of the `p`-adic integers.
It is a compact, totally disconnected topological commutative ring. -/
abbrev Zhat := Π p : Nat.Primes, ℤ_[(p : ℕ)]

example : CompactSpace Zhat := inferInstance
example : TotallyDisconnectedSpace Zhat := inferInstance

/-- Auxiliary: a Laurent series of valuation `≤ exp(-1)` (equivalently, with no coefficients
of exponent `≤ 0`) has zero polynomial part. -/
theorem truncLT_one_eq_zero_of_val (f : ℚ⸨X⸩) (h : Valued.v f ≤ exp (-1 : ℤ)) :
    HahnSeries.truncLT (1 : ℤ) f = 0 := by
  have hz : ∀ n : ℤ, n < 1 → f.coeff n = 0 := (valuation_le_iff_coeff_lt_eq_zero ℚ).mp h
  ext i
  simp only [HahnSeries.coeff_truncLT, HahnSeries.coeff_zero]
  split_ifs with hi
  · exact hz i hi
  · rfl

/-- **The polynomial-part floor is continuous.**  The floor `⌊f⌋ = truncLT 1 f` on
`Q((t))` is continuous for the `t`-adic topology: it is additive, and it vanishes on the
neighborhood `{f : v(f) ≥ 1}` of `0` (there `f` has no coefficients of exponent `≤ 0`),
so it is locally constant, hence continuous. -/
theorem laurentFloor_continuous : Continuous (fieldLaurentFloor (K := ℚ)) := by
  -- `fieldLaurentFloor = truncLT 1`; it is additive and vanishes on a neighborhood of 0.
  have hV : {f : ℚ⸨X⸩ | HahnSeries.truncLT (1 : ℤ) f = 0} ∈ 𝓝 (0 : ℚ⸨X⸩) := by
    rw [Valued.mem_nhds_zero]
    refine ⟨Units.mk0 (exp (-1 : ℤ)) WithZero.exp_ne_zero, ?_⟩
    intro x hx
    exact truncLT_one_eq_zero_of_val x (le_of_lt (by simpa using hx))
  have hCA : ContinuousAt (HahnSeries.truncLT (1 : ℤ) : ℚ⸨X⸩ → ℚ⸨X⸩) 0 := by
    have hEq : (HahnSeries.truncLT (1 : ℤ) : ℚ⸨X⸩ → ℚ⸨X⸩) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [hV] with f hf using hf
    have : Tendsto (HahnSeries.truncLT (1 : ℤ) : ℚ⸨X⸩ → ℚ⸨X⸩) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.congr' hEq.symm
    simpa [ContinuousAt] using this
  exact continuous_of_continuousAt_zero
    (HahnSeries.truncLTLinearMap (R := ℚ) (1 : ℤ)).toAddMonoidHom hCA

/-- **Example 9.5.**  The pointwise Gauss structure on `C(Ẑ, Q((t)))`: integer subring
`C(Ẑ, Q[t⁻¹])`, floor and Gauss map applied pointwise. -/
noncomputable def czHatGauss : GaussStructure C(Zhat, ℚ⸨X⸩) :=
  continuousMapGauss (X := Zhat) (fieldLaurentGauss ℚ) laurentFloor_continuous

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.GaussTransport
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.Example96
   ###################################################################### -/
section
/-!
# The asymptotic sequence ring `S/∼` as a Gauss structure (Example 9.6)

The paper's Example 9.6 records that the asymptotic sequence ring `S/∼` carries a Gauss
structure, and Theorem 9.9 states that the governing family map `Φ` is an **isomorphism of
Gauss structures** `S/∼ ≅ C(Ẑ, Q((t)))`.

Here we make this precise using the main ring isomorphism `governingGenIso`
(`(S ⧸ ker Φ) ≃+* C(Ẑ, Q((t)))`, from `RequestProject.QPCF.GoverningGeneral`) and the
pointwise Gauss structure on `C(Ẑ, Q((t)))` (Example 9.5).

* `czHatGaussProfinite` — the pointwise Gauss structure on `C(Ẑ, Q((t)))` (with `Ẑ` the
  profinite model of `RequestProject.QPCF.Profinite`), integer subring `C(Ẑ, Q[t⁻¹])`,
  floor applied pointwise.  (This is Example 9.5 over the profinite model of `Ẑ` used by
  the main isomorphism.)
* `asymSeqGauss` — **Example 9.6**: the Gauss structure on `S/∼` obtained by transporting
  `czHatGaussProfinite` across `governingGenIso`.
* `governingGaussIso` — **Theorem 9.9**: the governing family map is an isomorphism in the
  category `Gauss` between `asymSeqGauss` (`S/∼`) and `czHatGaussProfinite`
  (`C(Ẑ, Q((t)))`).  In particular it intertwines the floors and Gauss maps
  (`GaussIso.map_floor`, `GaussIso.map_gauss`).
-/

namespace QPCF

open GaussStructure
open scoped LaurentSeries

/-- **Example 9.5 over the profinite model of `Ẑ`.**  The pointwise Gauss structure on
`C(Ẑ, Q((t)))`, with `Ẑ` the profinite completion from `RequestProject.QPCF.Profinite`. -/
noncomputable def czHatGaussProfinite : GaussStructure C(ZHat, ℚ⸨X⸩) :=
  continuousMapGauss (X := ZHat) (fieldLaurentGauss ℚ) laurentFloor_continuous

/-- **Example 9.6.**  The Gauss structure on the asymptotic sequence ring `S/∼`,
transported from `C(Ẑ, Q((t)))` (Example 9.5) across the main isomorphism
`governingGenIso`. -/
noncomputable def asymSeqGauss :
    GaussStructure (govGenSubring ⧸ RingHom.ker govGenPhi) :=
  czHatGaussProfinite.transport governingGenIso

/-- **Theorem 9.9 (isomorphism of Gauss structures).**  The governing family map is an
isomorphism in the category `Gauss` between the asymptotic sequence ring `S/∼`
(`asymSeqGauss`) and `C(Ẑ, Q((t)))` (`czHatGaussProfinite`).  Its underlying ring
isomorphism is `governingGenIso`, and it intertwines the floors and the Gauss maps. -/
noncomputable def governingGaussIso :
    GaussIso asymSeqGauss czHatGaussProfinite :=
  GaussIso.ofRingEquiv czHatGaussProfinite governingGenIso

/-- The underlying ring isomorphism of `governingGaussIso` is `governingGenIso`. -/
theorem governingGaussIso_toRingEquiv :
    governingGaussIso.toRingEquiv = governingGenIso := rfl

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Convergents
   ###################################################################### -/
section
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
end



/- ######################################################################
   ##  RequestProject.QPCF.GoverningIso
   ###################################################################### -/
section
/-!
# The governing-family isomorphism, constant-family case (Theorems 4.4 / 9.9)

This file assembles the analytic bridge of `RequestProject.QPCF.Governing` into a genuine
**ring isomorphism**, the constant-family case of the paper's main theorem
(Theorems 1.3 / 4.4).

* `govSubring` — the subring `S₁ ⊆ (ℕ → ℝ)` of real sequences that are Poincaré-governed
  by *some* Laurent series (the constant-governing-family case of the sequence space `S`).
* `govPhi : S₁ →+* Q((t))` — the governing-family map `Φ` of Definition 3.8 (constant
  case): it sends a governed sequence to its (unique) governing Laurent series.  It is a
  ring homomorphism (Proposition 6.1) and **surjective** (realizability, Lemma 6.5).
* `govPhi_eq_iff_asymEquiv` — `Φ a = Φ b ↔ a ∼ b`: the kernel of `Φ` is exactly the
  asymptotic-equivalence relation `∼` (Definition 4.2), so the quotient below **is** the
  ring `S₁/∼`.
* `governingIso : (S₁ ⧸ ker Φ) ≃+* Q((t))` — the induced ring isomorphism `S₁/∼ ≅ Q((t))`.

The target `Q((t))` here is the constant-family subring of `C(Ẑ, Q((t)))`; the full
theorem replaces a single Laurent series by a continuous (locally constant) family over
`Ẑ`.
-/

namespace QPCF

open HahnSeries
open scoped LaurentSeries

/-- **The sequence space `S₁` (constant-family case).**  Real sequences governed by some
Laurent series form a subring of `(ℕ → ℝ)` under pointwise operations. -/
noncomputable def govSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ f : ℚ⸨X⸩, Governs f a}
  zero_mem' := ⟨0, Governs.zero⟩
  one_mem' := ⟨1, Governs.one⟩
  add_mem' := fun {_ _} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, Governs.add hf hg⟩
  mul_mem' := fun {_ _} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f * g, Governs.mul hf hg⟩
  neg_mem' := fun {_} ⟨f, hf⟩ => ⟨-f, Governs.neg hf⟩

/-- The Laurent series governing a member of `S₁` (chosen; unique by `Governs.unique`). -/
noncomputable def govSeries (x : govSubring) : ℚ⸨X⸩ := Classical.choose x.2

theorem govSeries_spec (x : govSubring) : Governs (govSeries x) x.1 :=
  Classical.choose_spec x.2

/-- Characterization of `govSeries`: it is *the* governing series. -/
theorem govSeries_eq_iff {x : govSubring} {f : ℚ⸨X⸩} :
    govSeries x = f ↔ Governs f x.1 := by
  constructor
  · rintro rfl; exact govSeries_spec x
  · intro h; exact Governs.unique (govSeries_spec x) h

/-- **The governing-family map `Φ` (Definition 3.8, constant-family case).**  A ring
homomorphism `S₁ →+* Q((t))`. -/
noncomputable def govPhi : govSubring →+* ℚ⸨X⸩ where
  toFun := govSeries
  map_one' := govSeries_eq_iff.mpr Governs.one
  map_zero' := govSeries_eq_iff.mpr Governs.zero
  map_add' x y :=
    govSeries_eq_iff.mpr (Governs.add (govSeries_spec x) (govSeries_spec y))
  map_mul' x y :=
    govSeries_eq_iff.mpr (Governs.mul (govSeries_spec x) (govSeries_spec y))

@[simp] theorem govPhi_apply (x : govSubring) : govPhi x = govSeries x := rfl

/-- **Realizability / surjectivity (Lemma 6.5).**  Every Laurent series is the governing
series of some sequence in `S₁`. -/
theorem govPhi_surjective : Function.Surjective govPhi := by
  intro f
  obtain ⟨a, ha⟩ := Governs.exists f
  exact ⟨⟨a, ⟨f, ha⟩⟩, govSeries_eq_iff.mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.**  `Φ a = Φ b ↔ a ∼ b`
(Definition 4.2 / Proposition 3.7(ii), constant case). -/
theorem govPhi_eq_iff_asymEquiv (x y : govSubring) :
    govPhi x = govPhi y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govPhi_apply] at h
    have hx : Governs (govSeries x) x.1 := govSeries_spec x
    have hy : Governs (govSeries y) y.1 := govSeries_spec y
    rw [h] at hx
    exact Governs.asymEquiv_of_eq hx hy
  · intro h
    simp only [govPhi_apply]
    have hx : Governs (govSeries x) x.1 := govSeries_spec x
    have hxy : Governs (govSeries x) y.1 := Governs.congr hx h
    exact Governs.unique hxy (govSeries_spec y)

/-- **The governing-family isomorphism (constant-family case of Theorems 4.4 / 9.9).**
The ring `S₁/∼` is isomorphic to `Q((t))`. -/
noncomputable def governingIso : (govSubring ⧸ RingHom.ker govPhi) ≃+* ℚ⸨X⸩ :=
  RingHom.quotientKerEquivOfSurjective govPhi_surjective

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.GoverningFamily
   ###################################################################### -/
section
/-!
# The governing-family isomorphism, residue-class case (Theorems 4.4 / 9.9)

This file generalizes `RequestProject.QPCF.GoverningIso` from a *constant* governing
Laurent series to a **residue-class-dependent family** of period `M`: an element of
`ZMod M → Q((t))`.  Such a family is exactly a locally constant function on the profinite
completion `Ẑ` that factors through `Z/MZ`, so this is the level-`M` piece of the paper's
target ring `C(Ẑ, Q((t)))` (Section 4.1); the full ring is the colimit over `M` of these.

Main definitions and results (all sorry-free, standard axioms only):

* `BigOpowOn`, `GovernsOn` — the `O`-relation and Poincaré governance *along a residue
  class* (a subset `S ⊆ ℕ`), obtained by guarding the constant-case definitions.
* `GovByMod M L a` — `(a_n)` is governed by the period-`M` family `L : ZMod M → Q((t))`:
  along each class `n ≡ r (mod M)`, `(a_n)` is governed by `L r` (Definition 3.1/3.2).
* Closure under the ring operations, uniqueness of the family (`govByMod_unique`),
  realizability (`GovByMod.exists`, Lemma 6.5), and compatibility with `∼`.
* `govModSubring`, `govModPhi : S^(M) →+* (ZMod M → Q((t)))`, `govModPhi_surjective`,
  `govModPhi_eq_iff_asymEquiv`.
* **`governingModIso : (S^(M) ⧸ ker Φ) ≅+* (ZMod M → Q((t)))`** — the induced ring
  isomorphism `S^(M)/∼ ≅ (ZMod M → Q((t)))`, the residue-class case of Theorems 4.4 / 1.3.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-! ## The `O`-relation and governance along a residue class -/

/-- `BigOpowOn S g e`: `g n = O(n^e)` as `n → ∞` *restricted to `n ∈ S`*. -/
def BigOpowOn (S : Set ℕ) (g : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |g n| ≤ C * (n : ℝ) ^ e

/-- An unrestricted `O`-bound restricts to any subset. -/
theorem BigOpow.toOn (S : Set ℕ) {g : ℕ → ℝ} {e : ℤ} (h : BigOpow g e) :
    BigOpowOn S g e := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn _ => hn⟩

theorem BigOpowOn.mono {S : Set ℕ} {g : ℕ → ℝ} {e e' : ℤ}
    (h : BigOpowOn S g e) (hee : e ≤ e') : BigOpowOn S g e' := by
  obtain ⟨ C, hC ⟩ := h;
  obtain ⟨ D, hD ⟩ := exists_nat_ge ( Max.max C 1 );
  use D;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'';
  refine' le_trans ( hn hn'' ) _;
  exact mul_le_mul ( le_trans ( le_max_left _ _ ) hD ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn' ) hee ) ( by positivity ) ( by exact_mod_cast Nat.cast_nonneg _ )

theorem BigOpowOn.add {S : Set ℕ} {g h : ℕ → ℝ} {e : ℤ}
    (hg : BigOpowOn S g e) (hh : BigOpowOn S h e) :
    BigOpowOn S (fun n => g n + h n) e := by
  rcases hg with ⟨ C₁, hC₁ ⟩ ; rcases hh with ⟨ C₂, hC₂ ⟩ ; refine' ⟨ C₁ + C₂, _ ⟩ ; filter_upwards [ hC₁, hC₂ ] with n hn₁ hn₂ ; intro hn ; simp_all +decide [ abs_le ];
  constructor <;> linarith

theorem BigOpowOn.mul {S : Set ℕ} {g h : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hg : BigOpowOn S g e₁) (hh : BigOpowOn S h e₂) :
    BigOpowOn S (fun n => g n * h n) (e₁ + e₂) := by
  obtain ⟨ C₁, hC₁ ⟩ := hg; obtain ⟨ C₂, hC₂ ⟩ := hh; use C₁ * C₂; filter_upwards [ hC₁, hC₂, Filter.eventually_gt_atTop 0 ] with n hn₁ hn₂ hn₃; simp_all +decide [ mul_assoc, mul_left_comm, mul_comm, zpow_add₀, ne_of_gt hn₃ ] ;
  intro hn; convert mul_le_mul ( hn₁ hn ) ( hn₂ hn ) ( by positivity ) ( by exact le_trans ( by positivity ) ( hn₁ hn ) ) using 1 ; ring;

/-- **Poincaré governance along a class `S`.** -/
def GovernsOn (S : Set ℕ) (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpowOn S (fun n => a n - pval f N n) (-(N + 1))

/-- Global governance restricts to any class. -/
theorem Governs.toOn (S : Set ℕ) {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) :
    GovernsOn S f a := fun N => (h N).toOn S

/-
`GovernsOn` depends only on the values of the sequence on the class.
-/
theorem GovernsOn.congr_seq {S : Set ℕ} {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (h : GovernsOn S f a) (hab : ∀ n ∈ S, a n = b n) : GovernsOn S f b := by
  intro N;
  obtain ⟨ C, hC ⟩ := h N;
  exact ⟨ C, by filter_upwards [ hC ] with n hn hn' using by simpa only [ hab n hn' ] using hn hn' ⟩

theorem GovernsOn.add {S : Set ℕ} {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovernsOn S f a) (hg : GovernsOn S g b) :
    GovernsOn S (f + g) (fun n => a n + b n) := by
  intro N;
  convert BigOpowOn.add ( hf N ) ( hg N ) using 1;
  ext n; rw [ pval_add ] ; ring;

theorem GovernsOn.mul {S : Set ℕ} {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovernsOn S f a) (hg : GovernsOn S g b) :
    GovernsOn S (f * g) (fun n => a n * b n) := by
  intro N
  set M' := (Int.natAbs N) + (Int.natAbs f.order) + (Int.natAbs g.order) + 1 with hM';
  convert BigOpowOn.add ( BigOpowOn.add ( BigOpowOn.add ( pval_mul_sub_bigOpow f g N M' _ _ _ |> BigOpow.toOn S ) ( BigOpowOn.mono ( BigOpowOn.mul ( pval_bigOpow f M' |> BigOpow.toOn S ) ( hg M' ) ) _ ) ) ( BigOpowOn.mono ( BigOpowOn.mul ( hf M' ) ( pval_bigOpow g M' |> BigOpow.toOn S ) ) _ ) ) ( BigOpowOn.mono ( BigOpowOn.mul ( hf M' ) ( hg M' ) ) _ ) using 1;
  grind;
  all_goals omega;

theorem GovernsOn.neg {S : Set ℕ} {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovernsOn S f a) :
    GovernsOn S (-f) (fun n => - a n) := by
  intro N
  obtain ⟨ C, hC ⟩ := hf N;
  use C;
  filter_upwards [ hC ] with n hn hn' using by rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp ( hn hn' ), show pval ( -f ) N n = -pval f N n from pval_neg f N n ] ;

/-
**Uniqueness of the governing series along an infinite class.**  If the class `S`
contains arbitrarily large integers, the series governing a sequence along `S` is
unique.
-/
theorem GovernsOn.unique {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S)
    {f g : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovernsOn S f a) (hg : GovernsOn S g a) : f = g := by
  -- By definition of `GovernsOn`, we have that `GovernsOn S (f - g) (fun _ => 0)`.
  have h_diff : GovernsOn S (f - g) (fun _ => 0) := by
    convert GovernsOn.add hf ( GovernsOn.neg hg ) using 1 ; ext ; norm_num ; ring;
    norm_num;
  by_contra h_nonzero;
  have h_coeff_nonzero : (f - g).coeff (f - g).order ≠ 0 := by
    grind +suggestions
  have h_order : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |(f - g).coeff (f - g).order * (n : ℝ) ^ (-(f - g).order)| ≤ C * (n : ℝ) ^ (-( (f - g).order + 1 )) := by
    obtain ⟨ C, hC ⟩ := h_diff ( f - g |> order );
    use C; filter_upwards [ hC ] with n hn hnS; simp_all +decide [ pval_eq_finset_sum ] ;
  have h_contradiction : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |(f - g).coeff (f - g).order| * (n : ℝ) ≤ C := by
    obtain ⟨ C, hC ⟩ := h_order; use C; filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn'; intro hn''; specialize hn hn''; simp_all +decide [ abs_mul, abs_of_nonneg ] ;
    convert mul_le_mul_of_nonneg_right hn ( show ( 0 : ℝ ) ≤ n ^ ( order ( f - g ) + 1 ) by positivity ) using 1 ; ring;
    · rw [ mul_assoc, ← zpow_neg, ← zpow_add₀ ( by positivity ) ] ; norm_num;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring ; norm_num [ hn'.ne' ];
  obtain ⟨ C, hC ⟩ := h_contradiction; simp_all +decide [ Filter.frequently_atTop ] ;
  obtain ⟨ a, ha ⟩ := hC; rcases hS ( a + ⌈C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)|⌉₊ + 1 ) with ⟨ b, hb₁, hb₂ ⟩ ; have := ha b ( by linarith ) hb₂ ; norm_num at this;
  nlinarith [ Nat.le_ceil ( C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)| ), show ( b : ℝ ) ≥ a + ⌈C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)|⌉₊ + 1 by exact_mod_cast hb₁, abs_pos.mpr ( show ( f.coeff ( order ( f - g ) ) - g.coeff ( order ( f - g ) ) : ℝ ) ≠ 0 by simpa [ sub_eq_iff_eq_add ] using h_coeff_nonzero ), mul_div_cancel₀ C ( ne_of_gt ( abs_pos.mpr ( show ( f.coeff ( order ( f - g ) ) - g.coeff ( order ( f - g ) ) : ℝ ) ≠ 0 by simpa [ sub_eq_iff_eq_add ] using h_coeff_nonzero ) ) ) ]

/-! ## Period-`M` governing families -/

variable (M : ℕ) [NeZero M]

/-- The residue class `{n : ℕ | n ≡ r (mod M)}`. -/
def classSet (r : ZMod M) : Set ℕ := {n | (↑n : ZMod M) = r}

/-
Each residue class contains arbitrarily large integers.
-/
theorem frequently_classSet (r : ZMod M) : ∃ᶠ n in atTop, n ∈ classSet M r := by
  -- For each $K$, choose $n = r.val + M * K$. Then $n \geq K$ and $n \equiv r \pmod{M}$.
  have h_exists_n : ∀ K : ℕ, ∃ n ≥ K, (n : ZMod M) = r := by
    intro K
    refine ⟨r.val + M * (K + 1), ?_, ?_⟩
    · nlinarith [ NeZero.pos M ]
    · simp
  exact Filter.frequently_atTop.mpr fun K => by obtain ⟨ n, hn₁, hn₂ ⟩ := h_exists_n K; exact ⟨ n, hn₁, hn₂ ⟩ ;

/-- **Governance by a period-`M` family (Definition 3.1/3.2).**  Along each residue class
`n ≡ r (mod M)`, the sequence is governed by `L r`. -/
def GovByMod (L : ZMod M → ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ r : ZMod M, GovernsOn (classSet M r) (L r) a

omit [NeZero M] in
theorem GovByMod.zero : GovByMod M (fun _ => 0) (fun _ => 0) := by
  intro r;
  convert Governs.toOn ( classSet M r ) _;
  convert Governs.zero

omit [NeZero M] in
theorem GovByMod.one : GovByMod M (fun _ => 1) (fun _ => 1) := by
  intro r;
  convert ( Governs.one ).toOn ( classSet M r ) using 1

omit [NeZero M] in
theorem GovByMod.add {L L' : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' b) :
    GovByMod M (fun r => L r + L' r) (fun n => a n + b n) := by
  intro r
  apply GovernsOn.add (hf r) (hg r)

omit [NeZero M] in
theorem GovByMod.mul {L L' : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' b) :
    GovByMod M (fun r => L r * L' r) (fun n => a n * b n) := by
  exact fun r => GovernsOn.mul ( hf r ) ( hg r )

omit [NeZero M] in
theorem GovByMod.neg {L : ZMod M → ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovByMod M L a) :
    GovByMod M (fun r => - L r) (fun n => - a n) := by
  intro r;
  convert GovernsOn.neg ( hf r ) using 1

/-
**Uniqueness of the governing family.**
-/
theorem govByMod_unique {L L' : ZMod M → ℚ⸨X⸩} {a : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' a) : L = L' := by
  funext r;
  apply GovernsOn.unique (frequently_classSet M r) (hf r) (hg r)

/-
**Compatibility with `∼`.**  Two sequences governed by the same period-`M` family are
asymptotically equivalent, and conversely.
-/
theorem GovByMod.asymEquiv_of_eq {L : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : GovByMod M L a) (hb : GovByMod M L b) : AsymEquiv a b := by
  convert Classical.not_not.1 _;
  intro h_neg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ¬BigOpow (fun n => a n - b n) (-k) := by
    convert Classical.not_forall.1 ( negligible_iff_bigOpow.not.mp h_neg ) using 1;
  -- For each r : ZMod M, there exist constants C_r such that for almost all n in classSet M r, |a n - b n| ≤ C_r * n^(-k).
  have h_const_r : ∀ r : ZMod M, ∃ C_r : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |a n - b n| ≤ C_r * (n : ℝ) ^ (-k) := by
    intro r
    obtain ⟨C_r, hC_r⟩ : ∃ C_r : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |a n - pval (L r) (k - 1) n| ≤ C_r * (n : ℝ) ^ (-(k - 1 + 1)) := by
      exact ha r ( k - 1 )
    obtain ⟨C_r', hC_r'⟩ : ∃ C_r' : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |b n - pval (L r) (k - 1) n| ≤ C_r' * (n : ℝ) ^ (-(k - 1 + 1)) := by
      exact hb r ( k - 1 )
    use C_r + C_r';
    filter_upwards [ hC_r, hC_r' ] with n hn hn' hn'' using by rw [ add_mul ] ; exact abs_le.mpr ⟨ by ring_nf at *; linarith [ abs_le.mp ( hn hn'' ), abs_le.mp ( hn' hn'' ) ], by ring_nf at *; linarith [ abs_le.mp ( hn hn'' ), abs_le.mp ( hn' hn'' ) ] ⟩ ;
  choose C_r hC_r using h_const_r;
  refine' hk ⟨ Finset.univ.sup' Finset.univ_nonempty fun r => |C_r r|, _ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1, Filter.eventually_all.mpr fun r => hC_r r ] with n hn hn' using le_trans ( hn' _ <| by aesop ) <| mul_le_mul_of_nonneg_right ( le_trans ( le_abs_self _ ) <| Finset.le_sup' ( fun r => |C_r r| ) <| Finset.mem_univ _ ) <| by positivity;

omit [NeZero M] in
theorem GovByMod.congr {L : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : GovByMod M L a) (hab : AsymEquiv a b) : GovByMod M L b := by
  intro r N; specialize ha r N; exact (by
  obtain ⟨ C, hC ⟩ := ha; obtain ⟨ D, hD ⟩ := negligible_iff_bigOpow.mp hab ( N + 1 ) ; use C + D; filter_upwards [ hC, hD ] with n hn hn' ; simp_all +decide [ sub_eq_add_neg ] ;
  intro hn''; rw [ add_mul ] ; exact abs_le.mpr ⟨ by linarith [ abs_le.mp ( hn hn'' ), abs_le.mp hn' ], by linarith [ abs_le.mp ( hn hn'' ), abs_le.mp hn' ] ⟩ ;);

/-
**Realizability (Lemma 6.5).**  Every period-`M` family governs some real sequence,
namely `n ↦ borelSeq (L ↑n) n`.
-/
omit [NeZero M] in
theorem GovByMod.exists (L : ZMod M → ℚ⸨X⸩) : ∃ a : ℕ → ℝ, GovByMod M L a := by
  -- Let's choose any $a$ such that $a \equiv L r \pmod{M}$ for each $r \in \mathbb{Z}/M\mathbb{Z}$.
  use fun n => borelSeq (L (n : ZMod M)) n;
  intro r; exact (Governs.toOn (classSet M r) (governs_borelSeq (L r))).congr_seq (fun n hn => by simp [hn.symm])

/-! ## The isomorphism -/

/-- **The period-`M` sequence space `S^(M)`.** -/
noncomputable def govModSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ L : ZMod M → ℚ⸨X⸩, GovByMod M L a}
  zero_mem' := ⟨fun _ => 0, GovByMod.zero M⟩
  one_mem' := ⟨fun _ => 1, GovByMod.one M⟩
  add_mem' := fun {_ _} ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨fun r => L r + L' r, GovByMod.add M hL hL'⟩
  mul_mem' := fun {_ _} ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨fun r => L r * L' r, GovByMod.mul M hL hL'⟩
  neg_mem' := fun {_} ⟨L, hL⟩ => ⟨fun r => - L r, GovByMod.neg M hL⟩

/-- The period-`M` family governing a member of `S^(M)` (chosen; unique). -/
noncomputable def govModFamily (x : govModSubring M) : ZMod M → ℚ⸨X⸩ :=
  Classical.choose x.2

omit [NeZero M] in
theorem govModFamily_spec (x : govModSubring M) : GovByMod M (govModFamily M x) x.1 :=
  Classical.choose_spec x.2

theorem govModFamily_eq_iff {x : govModSubring M} {L : ZMod M → ℚ⸨X⸩} :
    govModFamily M x = L ↔ GovByMod M L x.1 := by
  constructor
  · rintro rfl; exact govModFamily_spec M x
  · intro h; exact govByMod_unique M (govModFamily_spec M x) h

/-- **The governing-family map `Φ` (Definition 3.8, residue-class case).** -/
noncomputable def govModPhi : govModSubring M →+* (ZMod M → ℚ⸨X⸩) where
  toFun := govModFamily M
  map_one' := govModFamily_eq_iff M |>.mpr (GovByMod.one M)
  map_zero' := govModFamily_eq_iff M |>.mpr (GovByMod.zero M)
  map_add' x y :=
    govModFamily_eq_iff M |>.mpr (GovByMod.add M (govModFamily_spec M x) (govModFamily_spec M y))
  map_mul' x y :=
    govModFamily_eq_iff M |>.mpr (GovByMod.mul M (govModFamily_spec M x) (govModFamily_spec M y))

@[simp] theorem govModPhi_apply (x : govModSubring M) : govModPhi M x = govModFamily M x := rfl

/-- **Realizability / surjectivity (Lemma 6.5).** -/
theorem govModPhi_surjective : Function.Surjective (govModPhi M) := by
  intro L
  obtain ⟨a, ha⟩ := GovByMod.exists M L
  exact ⟨⟨a, ⟨L, ha⟩⟩, govModFamily_eq_iff M |>.mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govModPhi_eq_iff_asymEquiv (x y : govModSubring M) :
    govModPhi M x = govModPhi M y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govModPhi_apply] at h
    have hx := govModFamily_spec M x
    have hy := govModFamily_spec M y
    rw [h] at hx
    exact GovByMod.asymEquiv_of_eq M hx hy
  · intro h
    simp only [govModPhi_apply]
    have hx := govModFamily_spec M x
    have hxy : GovByMod M (govModFamily M x) y.1 := GovByMod.congr M hx h
    exact govByMod_unique M hxy (govModFamily_spec M y)

/-- **The residue-class governing isomorphism (residue-class case of Theorems 4.4 / 9.9).**
The ring `S^(M)/∼` is isomorphic to `ZMod M → Q((t))`. -/
noncomputable def governingModIso :
    (govModSubring M ⧸ RingHom.ker (govModPhi M)) ≃+* (ZMod M → ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective (govModPhi_surjective M)

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.QuasiPoly
   ###################################################################### -/
section
open scoped BigOperators
open Polynomial

/-!
# Quasi-polynomials and the floor of a rational polynomial

This file formalizes:

* `IsQuasiPoly` (Definition 2.1): a function `f : ℕ → ℤ` is a *quasi-polynomial* if
  there is a period `D > 0` and a family of rational polynomials indexed by residues
  `mod D` such that `f n = g (n mod D)` evaluated at `n`.
* `fract_poly_periodic`: for `P ∈ ℚ[x]`, the fractional part `n ↦ {P(n)}` is periodic;
  its period divides the lcm `D` of the denominators of the coefficients of `P`.
* `floor_isQuasiPoly` (Lemma 2.2): for any `P ∈ ℚ[x]`, the function `n ↦ ⌊P(n)⌋`
  is a quasi-polynomial.
-/

namespace QPCF

/-- **Definition 2.1.**  A function `f : ℕ → ℤ` is a *quasi-polynomial* of period `D`
if there is a family `g : ZMod D → ℚ[x]` of rational polynomials such that
`f n = (g (n mod D))(n)` for every `n`. -/
def IsQuasiPoly (f : ℕ → ℤ) : Prop :=
  ∃ (D : ℕ), 0 < D ∧ ∃ (g : ZMod D → Polynomial ℚ),
    ∀ n : ℕ, (f n : ℚ) = (g (n : ZMod D)).eval (n : ℚ)

/-
A period `D` divisible by every coefficient denominator makes `P` change by an
integer under a shift by `D`: `P(n + D) - P(n) ∈ ℤ`.
-/
theorem poly_eval_shift_sub_int (P : Polynomial ℚ) (D : ℕ)
    (hD : ∀ i, ((P.coeff i).den : ℕ) ∣ D) (n : ℤ) :
    ∃ z : ℤ, P.eval (((n : ℤ) + D : ℤ) : ℚ) - P.eval ((n : ℤ) : ℚ) = (z : ℚ) := by
  -- For each $i$, show that $c_i(n+D)^i - c_in^i$ is an integer.
  have h_term_int (i : ℕ) : ∃ z : ℤ, (P.coeff i) * ((n + D : ℚ) ^ i - n ^ i) = z := by
    -- Consider the term $c_i((n+D)^i - n^i)$.
    obtain ⟨c, hc⟩ : ∃ c : ℚ, P.coeff i = c ∧ ∃ k : ℤ, c * D = k := by
      obtain ⟨ k, hk ⟩ := hD i;
      simp +decide [ hk ];
      exact ⟨ ( P.coeff i |> Rat.num ) * k, by push_cast; rw [ ← mul_assoc, ← Rat.mul_den_eq_num ] ⟩;
    obtain ⟨ k, hk ⟩ := hc.2; use k * ( ∑ j ∈ Finset.range i, ( n + D ) ^ j * n ^ ( i - 1 - j ) ) ; simp_all +decide [ ← geom_sum₂_mul ] ; ring;
    rw [ ← hk, mul_comm ];
  choose! z hz using h_term_int; use ∑ i ∈ P.support, z i; simp +decide [ Polynomial.eval_eq_sum, Polynomial.sum_def ] ;
  simp +decide only [← hz, mul_sub, Finset.sum_sub_distrib]

/-
The fractional part of a rational polynomial evaluated at integers is periodic:
there is a period `D > 0` such that `{P(m)} = {P(n)}` whenever `m ≡ n (mod D)`.
-/
theorem fract_poly_periodic (P : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ m n : ℕ, m ≡ n [MOD D] →
      Int.fract (P.eval (m : ℚ)) = Int.fract (P.eval (n : ℚ)) := by
  obtain ⟨ D, hD_pos, hD ⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, ((P.coeff i).den : ℕ) ∣ D := by
    use ∏ i ∈ P.support, (P.coeff i).den;
    exact ⟨ Finset.prod_pos fun i hi => Rat.pos _, fun i => if hi : i ∈ P.support then Finset.dvd_prod_of_mem _ hi else by aesop ⟩;
  -- Then use poly_eval_shift_sub_int: for this D, ∀ n:ℤ, ∃ z, P.eval((n+D:ℤ):ℚ) - P.eval(n:ℚ) = z. This means P(n+D) ≡ P(n) mod 1, so Int.fract(P(n+D)) = Int.fract(P(n)) (since Int.fract is invariant under adding integers: Int.fract (a + z) = Int.fract a).
  have h_shift : ∀ n : ℕ, Int.fract (P.eval ((n + D : ℕ) : ℚ)) = Int.fract (P.eval (n : ℚ)) := by
    intro n
    have h_diff : ∃ z : ℤ, (P.eval ((n + D : ℕ) : ℚ)) - (P.eval ((n : ℕ) : ℚ)) = z := by
      convert poly_eval_shift_sub_int P D hD n using 1;
    rw [ Int.fract_eq_fract ] ; aesop;
  refine' ⟨ D, hD_pos, fun m n hmn => _ ⟩;
  -- By definition of modular equivalence, there exists some integer $k$ such that $m = n + kD$ or $n = m + kD$.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = n + k * D ∨ n = m + k * D := by
    rw [ ← Nat.mod_add_div m D, ← Nat.mod_add_div n D, hmn ];
    cases le_total ( m / D ) ( n / D ) <;> [ exact ⟨ n / D - m / D, Or.inr <| by nlinarith [ Nat.sub_add_cancel ‹_› ] ⟩ ; exact ⟨ m / D - n / D, Or.inl <| by nlinarith [ Nat.sub_add_cancel ‹_› ] ⟩ ];
  rcases hk with ( rfl | rfl ) <;> induction' k with k ih <;> simp_all +decide [ Nat.succ_mul, ← add_assoc ];
  · specialize h_shift ( n + k * D ) ; aesop;
  · exact Eq.symm ( by simpa [ add_assoc ] using h_shift ( m + k * D ) )

/-
**Lemma 2.2 (Floor of a rational polynomial).**  For any `P ∈ ℚ[x]`, the function
`n ↦ ⌊P(n)⌋` is a quasi-polynomial.
-/
theorem floor_isQuasiPoly (P : Polynomial ℚ) :
    IsQuasiPoly (fun n => ⌊P.eval (n : ℚ)⌋) := by
  -- By fract_poly_periodic, there exists a period $D > 0$ such that $\{P(n)\}$ is periodic.
  obtain ⟨D, hD_pos, hD_period⟩ : ∃ D : ℕ, 0 < D ∧ ∀ m n : ℕ, m ≡ n [MOD D] → Int.fract (P.eval (m : ℚ)) = Int.fract (P.eval (n : ℚ)) := fract_poly_periodic P;
  refine' ⟨ D, hD_pos, fun z => P - Polynomial.C ( Int.fract ( P.eval ( z.val : ℚ ) ) ), fun n => _ ⟩ ; ring_nf ;
  simp +decide [ ZMod.val_natCast, hD_period _ _ ( Nat.mod_modEq _ _ ) ]

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.PerResidueStability
   ###################################################################### -/
section
/-!
# SPEC — Per-residue ordered stability and unconditional Theorem 7.1

**Status: COMPLETE.  All proof obligations `O1`–`O12` (and their supporting lemmas) are
discharged with no `sorry`/`admit`; this file is part of the verified build (imported by
`RequestProject.Main`).**

This file states the *strongest true* forms of Theorem 3.6(i) and Theorem 7.1:

* the **branch Gauss tower** `btower` — the paper's Definition 2.4 / Construction 2.5
  made honest: the formal floor is taken *per residue class*, with the fractional
  constant of the polynomial part (Lemma 2.2) and the sign correction (Corollary 2.3)
  both branch-indexed.  This is the object the paper's single-series `ogaussG` cannot
  represent (the formal partial quotients are genuine period-`>1` quasi-polynomials);

* **`per_residue_stability`** (Theorem 3.6′): for `a` governed by an irrational `L`,
  the real partial quotients along a residue class eventually equal the branch formal
  floor values.  Replaces the unsatisfiable `hint` of `full_stability_i` by the
  *provable* per-class integrality `bfloorVal_intVal` (O3);

* **`btower_order_infinitely_neg`** (Lemma 5.2′, per branch): every branch tower of an
  irrational series has infinitely many pole depths.  The existing
  `ogaussG_order_infinitely_neg` is the trivial-branch case;

* **`collective_unboundedness_ratPow_unconditional`** (Theorem 7.1, final form): no
  `htend`, no `hstab` — the hypotheses of `collective_unboundedness_ratPow_corrected`
  are discharged via the limit-point (branch) route, which needs only *per-branch*
  degree growth, not the unproved all-classes-uniform divergence.

## Architecture (what reuses what)

The error-budget analysis is **not** redone.  The chain is:

  `Governs L a`
    ──(O6: relativize `formal_stability_i_governs` to a class)──▶
  `realPQ m (a n) = ⌊realGaussIter m (pval L K n)⌋` on the class, given class-nondegeneracy
    ──(O5: branch nondegeneracy, from O4 branch positivity)──▶  hypothesis discharged
    ──(O7: tracking identity `⌊realGaussIter m (pval L K n)⌋ = bfloorVal (btower m)`)──▶
  `per_residue_stability` (O8)
    ──(O9: pole depths diverge along the class; O10: branch degree growth;
       O11: pigeonhole branch through `S`)──▶
  `collective_unboundedness_ratPow_unconditional` (O12).
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-! ## §A.  Rational Poincaré values and the per-class floor data -/

/-- ℚ-valued Poincaré truncation (the ℚ-lift of `pval`). -/
noncomputable def pvalQ (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) : ℚ :=
  ∑ᶠ (k : ℤ) (_ : k ≤ N), f.coeff k * (n : ℚ) ^ (-k)

/-
**O1.**  `pvalQ` casts to `pval`.  (Finite sum, coefficientwise; routine.)
-/
theorem pvalQ_cast (f : ℚ⸨X⸩) (N : ℤ) (n : ℕ) :
    ((pvalQ f N n : ℚ) : ℝ) = pval f N n := by
  unfold QPCF.pvalQ QPCF.pval;
  erw [ finsum_eq_sum_of_support_subset ];
  case s => exact Finset.Icc f.order N;
  · rw [ eq_comm, finsum_eq_sum_of_support_subset ];
    rw [ Rat.cast_sum ];
    congr! 1;
    · by_cases h : ‹ℤ› ≤ N <;> aesop;
    · intro k hk; by_cases hk' : k ≤ N <;> simp_all +decide [ Function.support ] ;
      exact le_of_not_gt fun h => hk.1 <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order h ] ;
  · intro k hk; contrapose! hk; simp_all +decide [ Function.support ] ;
    by_cases h : k ≤ N <;> simp_all +decide [ HahnSeries.coeff ];
    · exact Or.inl <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; exact lt_of_not_ge fun hk' => by linarith [ hk hk' ] ;
    · simp +decide [ h.not_ge ]

/-- `D` is a *floor period* of `F`: the fractional part of the polynomial-part value
`pvalQ F 0 n` is constant on residue classes mod `D` (paper Lemma 2.2). -/
def IsFloorPeriod (F : ℚ⸨X⸩) (D : ℕ) : Prop :=
  0 < D ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≡ n [MOD D] →
    Int.fract (pvalQ F 0 m) = Int.fract (pvalQ F 0 n)

/-
The polynomial-part value `pvalQ F 0 n` is, as a function of `n`, the evaluation of a
fixed rational polynomial (finitely many nonzero coefficients of `F` at exponents `≤ 0`).
-/
theorem exists_poly_pvalQ_zero (F : ℚ⸨X⸩) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, pvalQ F 0 n = P.eval (n : ℚ) := by
  use ∑ k ∈ Finset.Icc F.order 0, Polynomial.C (F.coeff k) * Polynomial.X ^ (-k).toNat;
  intro n
  simp [pvalQ];
  rw [ finsum_eq_sum_of_support_subset ];
  case s => exact Finset.Icc ( order F ) 0;
  · simp +decide [ Polynomial.eval_finset_sum ];
    refine' Finset.sum_congr rfl fun x hx => _;
    cases x <;> aesop;
  · intro k hk; simp_all +decide [ Function.support ] ;
    by_cases hk' : k ≤ 0 <;> simp_all +decide [ HahnSeries.order_le_of_coeff_ne_zero ]

/-- **O2.**  Every Laurent series has a floor period (paper Lemma 2.2).
Proof route: the polynomial part is a finite ℚ-linear combination of powers; take `D` =
lcm of coefficient denominators and apply `fract_poly_periodic` (already proved in
`QuasiPoly.lean`).  Also record divisibility stability: any multiple of a floor period
is a floor period (needed for the refining schedule). -/
theorem isFloorPeriod_exists (F : ℚ⸨X⸩) : ∃ D : ℕ, IsFloorPeriod F D := by
  obtain ⟨P, hP⟩ := exists_poly_pvalQ_zero F
  obtain ⟨D, hD_pos, hD⟩ := fract_poly_periodic P
  exact ⟨D, hD_pos, fun m n _ _ hmn => by rw [hP m, hP n]; exact hD m n hmn⟩

theorem IsFloorPeriod.of_dvd {F : ℚ⸨X⸩} {D D' : ℕ} (h : IsFloorPeriod F D)
    (hD' : 0 < D') (hdvd : D ∣ D') : IsFloorPeriod F D' := by
  exact ⟨ hD', fun m n hm hn hmn => h.2 m n hm hn <| hmn.of_dvd hdvd ⟩

/-- The branch fractional constant `ρ_r` of `F` on the class `r mod D`
(evaluated at the representative `r % D + D ≥ 1`). -/
noncomputable def bconst (F : ℚ⸨X⸩) (D r : ℕ) : ℚ :=
  Int.fract (pvalQ F 0 (r % D + D))

/-- The branch sign-correction predicate (Corollary 2.3, second bullet, per class):
the polynomial part is integer-valued on the class (`ρ_r = 0`) and the strictly
positive-exponent tail has negative leading coefficient. -/
def bcorr (F : ℚ⸨X⸩) (D r : ℕ) : Prop :=
  bconst F D r = 0 ∧ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0

noncomputable instance (F : ℚ⸨X⸩) (D r : ℕ) : Decidable (bcorr F D r) :=
  Classical.dec _

/-- The **branch fractional part**: what remains of `F` after subtracting the branch
floor.  `= (positive tail) + C (ρ_r + [correction])`.  Branch analog of `ofractG`;
reduces to it when `D = 1` and the polynomial part is integral. -/
noncomputable def bfract (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ :=
  (F - HahnSeries.truncLT (1 : ℤ) F) +
    HahnSeries.C (bconst F D r + if bcorr F D r then 1 else 0)

/-- The **branch Gauss map** `G_r(F) = 1/{F}_r`. -/
noncomputable def bgauss (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ := (bfract F D r)⁻¹

/-- The branch formal floor **value** at `n` (a rational; integer on the class by O3). -/
noncomputable def bfloorVal (F : ℚ⸨X⸩) (D r n : ℕ) : ℚ :=
  pvalQ F 0 n - bconst F D r - (if bcorr F D r then 1 else 0)

/-
**O3 (the `hint` replacement — per-class integrality).**  On its residue class, the
branch floor value is an integer.  This is exactly paper Lemma 2.2 + Corollary 2.3 per
class, and is the *provable* statement that replaces the unsatisfiable global `hint` of
`full_stability_i`.  Proof route: `IsFloorPeriod` gives `Int.fract (pvalQ F 0 n) =
bconst F D r` on the class; subtracting it (and the 0/1 correction) lands in ℤ.
-/
theorem bfloorVal_intVal {F : ℚ⸨X⸩} {D : ℕ} (hper : IsFloorPeriod F D) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hclass : n ≡ r [MOD D]) :
    ∃ z : ℤ, bfloorVal F D r n = (z : ℚ) := by
  obtain ⟨ P, hP ⟩ := exists_poly_pvalQ_zero F;
  -- By definition of $bconst$, we know that $Int.fract (P.eval (n : ℚ)) = bconst F D r$.
  have h_fract_eq : Int.fract (P.eval (n : ℚ)) = bconst F D r := by
    convert hper.2 n ( r % D + D ) hn ( by linarith [ Nat.zero_le ( r % D ), hper.1 ] ) _ using 1;
    · rw [ hP ];
    · simp_all +decide [ Nat.ModEq ];
  unfold bfloorVal;
  split_ifs <;> [ exact ⟨ ⌊P.eval ( n : ℚ ) ⌋ - 1, by push_cast; linarith [ Int.fract_add_floor ( P.eval ( n : ℚ ) ), hP n ] ⟩ ; exact ⟨ ⌊P.eval ( n : ℚ ) ⌋, by linarith [ Int.fract_add_floor ( P.eval ( n : ℚ ) ), hP n ] ⟩ ]

/-- The "rational offset" by which `bfract F D r` differs from `F`:
`bfract F D r = F - boffset F D r`, and `boffset` is a rational function. -/
noncomputable def boffset (F : ℚ⸨X⸩) (D r : ℕ) : ℚ⸨X⸩ :=
  HahnSeries.truncLT (1 : ℤ) F - HahnSeries.C (bconst F D r + if bcorr F D r then 1 else 0)

theorem bfract_eq_sub (F : ℚ⸨X⸩) (D r : ℕ) : bfract F D r = F - boffset F D r := by
  unfold bfract boffset; ring

theorem isRat_boffset (F : ℚ⸨X⸩) (D r : ℕ) : IsRat (boffset F D r) := by
  unfold boffset;
  have h_truncLT : IsRat (HahnSeries.truncLT (1 : ℤ) F) := by
    apply_rules [ isRat_of_support_finite ];
    refine' Set.Finite.subset ( Set.finite_Icc ( F.order ) 0 ) _;
    intro k hk; simp_all +decide [ HahnSeries.coeff_truncLT ] ;
    exact ⟨ HahnSeries.order_le_of_coeff_ne_zero hk.2, by linarith ⟩;
  convert QPCF.IsRat.add h_truncLT ( QPCF.IsRat.neg ( QPCF.isRat_single 0 ( bconst F _ r + if bcorr F _ r then 1 else 0 ) ) ) using 1;
  rw [ sub_eq_add_neg ];
  congr! 1

/-
**O4 (branch positivity / non-degeneracy, formal side).**  For irrational `F`, the
branch fractional part is nonzero, supported in exponents `≥ 0`, and has **positive**
leading coefficient.  Branch analog of `ofractG_order_nonneg` +
`ofractG_leadingCoeff_pos`; same case analysis (`ρ_r > 0`: constant leads; `ρ_r = 0`,
tail-positive: tail leads; `ρ_r = 0`, tail-negative: the correction constant `1` leads).
Irrationality of `F` rules out `bfract = 0` since the positive tail of an irrational
series is nonzero.
-/
theorem bfract_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    bfract F D r ≠ 0 := by
  intro h_zero
  have h_eq : F = boffset F D r := by
    exact eq_of_sub_eq_zero ( bfract_eq_sub F D r ▸ h_zero );
  exact hF <| h_eq ▸ isRat_boffset F D r

theorem bfract_order_nonneg (F : ℚ⸨X⸩) (D r : ℕ) : 0 ≤ (bfract F D r).order := by
  by_contra h;
  -- By definition of $bfract$, we know that its coefficients at negative indices are zero.
  have h_coeff_zero : ∀ (i : ℤ), i < 0 → (bfract F D r).coeff i = 0 := by
    intros i hi; simp +decide [ bfract, hi ] ;
    rw [ if_pos ( by linarith ) ] ; ring;
    erw [ HahnSeries.coeff_single ] ; aesop;
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i < 0 ∧ (bfract F D r).coeff i ≠ 0 := by
    grind +suggestions;
  exact hi.2 ( h_coeff_zero i hi.1 )

/-
For irrational `F`, the strictly-positive-exponent tail is nonzero.
-/
theorem bfract_tail_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) :
    F - HahnSeries.truncLT (1 : ℤ) F ≠ 0 := by
  contrapose! hF;
  -- Apply the lemma that states if the support of an element is finite, then it is rational.
  apply isRat_of_support_finite;
  rw [ sub_eq_zero ] at hF;
  convert Set.Finite.subset ( Set.finite_Icc F.order 0 ) _;
  intro k hk; rw [ hF ] at hk; simp +decide [ truncLT ] at hk ⊢;
  exact ⟨ HahnSeries.order_le_of_coeff_ne_zero hk.2, by linarith ⟩

/-
The coefficient of `bfract` at exponent `0` is the branch constant `+` correction.
-/
theorem bfract_coeff_zero (F : ℚ⸨X⸩) (D r : ℕ) :
    (bfract F D r).coeff 0 = bconst F D r + (if bcorr F D r then 1 else 0) := by
  unfold bfract bconst bcorr;
  unfold bconst; simp +decide [ HahnSeries.coeff_truncLT ] ;
  split_ifs <;> simp +decide [ *, HahnSeries.coeff_one, HahnSeries.coeff_single ];
  erw [ HahnSeries.coeff_single ] ; aesop

theorem bfract_leadingCoeff_pos {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    0 < (bfract F D r).leadingCoeff := by
  by_cases hcase : bconst F D r + (if bcorr F D r then 1 else 0) ≠ 0;
  · have h_order : (bfract F D r).order = 0 := by
      apply le_antisymm;
      · apply HahnSeries.order_le_of_coeff_ne_zero;
        rw [ bfract_coeff_zero ] ; aesop;
      · exact bfract_order_nonneg F D r;
    have h_leadingCoeff : (bfract F D r).leadingCoeff = (bfract F D r).coeff 0 := by
      grind +suggestions;
    rw [ h_leadingCoeff, bfract_coeff_zero ];
    exact lt_of_le_of_ne ( add_nonneg ( Int.fract_nonneg _ ) ( by split_ifs <;> norm_num ) ) ( Ne.symm hcase );
  · have h_bfract_eq_tail : bfract F D r = F - HahnSeries.truncLT (1 : ℤ) F := by
      simp_all +decide [ bfract, boffset ];
    have h_leadingCoeff_pos : 0 ≤ (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff := by
      contrapose! hcase; simp_all +decide [ bcorr ] ;
      split_ifs <;> simp_all +decide [ bconst ];
    exact h_bfract_eq_tail ▸ lt_of_le_of_ne h_leadingCoeff_pos ( Ne.symm <| by simpa [ h_bfract_eq_tail ] using bfract_ne_zero hF D r )

/-
`1 - bfract` is supported on nonnegative exponents (analog of
`oneSub_ofractG_order_nonneg`).
-/
theorem oneSub_bfract_order_nonneg (F : ℚ⸨X⸩) (D r : ℕ) :
    0 ≤ ((1 : ℚ⸨X⸩) - bfract F D r).order := by
  by_contra h_neg_order;
  -- Since $order (1 - bfract F D r) < 0$, there exists some $i < 0$ such that $(1 - bfract F D r).coeff i ≠ 0$.
  obtain ⟨i, hi_neg, hi_coeff⟩ : ∃ i : ℤ, i < 0 ∧ (1 - bfract F D r).coeff i ≠ 0 := by
    by_contra h_contra;
    exact h_neg_order <| le_of_not_gt fun h => h_contra <| by have := HahnSeries.coeff_order_ne_zero ( show ( 1 - bfract F D r ) ≠ 0 from fun h' => by simp_all +decide ) ; aesop;
  rw [ HahnSeries.coeff_sub, HahnSeries.coeff_one ] at hi_coeff;
  exact hi_coeff <| by rw [ HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_lt_of_le hi_neg <| bfract_order_nonneg F D r ] ; split_ifs <;> norm_num ; linarith;

/-
`1 - bfract` has positive leading coefficient: the branch fractional part is `< 1` in
the `t`-infinitesimal ordering (analog of `oneSub_ofractG_leadingCoeff_pos`).
-/
theorem oneSub_bfract_leadingCoeff_pos {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    0 < ((1 : ℚ⸨X⸩) - bfract F D r).leadingCoeff := by
  by_cases h_bcorr : bcorr F D r;
  · -- In this case, `bcorr F D r` is true, so `bconst F D r = 0` and `P.leadingCoeff < 0`.
    have h_bconst_zero : bconst F D r = 0 := by
      exact h_bcorr.1
    have h_P_neg : (F - HahnSeries.truncLT (1 : ℤ) F).leadingCoeff < 0 := by
      exact h_bcorr.2;
    have h_oneSub_bfract_eq_neg_P : 1 - bfract F D r = -(F - HahnSeries.truncLT (1 : ℤ) F) := by
      unfold bfract; aesop;
    rw [ h_oneSub_bfract_eq_neg_P, HahnSeries.leadingCoeff_neg ] ; linarith!;
  · -- Since $bcorr F D r$ is false, $bfract F D r$ has a positive leading coefficient.
    have h_leadingCoeff_pos : 0 < (1 - bfract F D r).coeff 0 := by
      simp_all +decide [ bfract, bconst ];
      erw [ HahnSeries.coeff_single ] ; norm_num;
      exact Int.fract_lt_one _;
    have h_order_zero : (1 - bfract F D r).order = 0 := by
      refine' le_antisymm _ _;
      · contrapose! h_leadingCoeff_pos;
        rw [ HahnSeries.coeff_eq_zero_of_lt_order ] ; aesop;
      · convert oneSub_bfract_order_nonneg F D r using 1;
    grind +suggestions

theorem oneSub_bfract_ne_zero {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    (1 : ℚ⸨X⸩) - bfract F D r ≠ 0 := by
  intro h
  have := oneSub_bfract_leadingCoeff_pos hF D r
  rw [h] at this; simp at this

/-
**Quantitative two-sided non-degeneracy of the branch fractional value.**
For irrational `F`, at a truncation order `K` above the relevant `t`-adic orders, the
Poincaré value `pval (bfract F D r) K n` is pinched into `(0,1)` by a fixed negative power
of `n` (analog of `pval_ofractG_mem_Ioo`, quantitative form).
-/
theorem bfract_pval_nondeg {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) (K : ℤ)
    (hK1 : (bfract F D r).order ≤ K) (hK2 : ((1 : ℚ⸨X⸩) - bfract F D r).order ≤ K) :
    ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M ≤ pval (bfract F D r) K n ∧
        pval (bfract F D r) K n ≤ 1 - c / (n : ℝ) ^ M := by
  obtain ⟨o1, ho1⟩ : ∃ o1 : ℕ, (bfract F D r).order = o1 := by
    exact ⟨ Int.toNat ( order ( bfract F D r ) ), by rw [ Int.toNat_of_nonneg ( bfract_order_nonneg F D r ) ] ⟩
  obtain ⟨o2, ho2⟩ : ∃ o2 : ℕ, ((1 : ℚ⸨X⸩) - bfract F D r).order = o2 := by
    exact ⟨ Int.toNat ( order ( 1 - bfract F D r ) ), by rw [ Int.toNat_of_nonneg ( oneSub_bfract_order_nonneg F D r ) ] ⟩;
  -- By `pval_mul_pow_tendsto`, we have `pval (bfract F D r) K n * n^o1 → L1` and `pval (1 - bfract F D r) K n * n^o2 → L2`.
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ, 0 < L1 ∧ Filter.Tendsto (fun n : ℕ => pval (bfract F D r) K n * (n : ℝ) ^ o1) Filter.atTop (nhds L1) := by
    have := @pval_mul_pow_tendsto;
    have := bfract_leadingCoeff_pos hF D r; simp_all +decide [ HahnSeries.leadingCoeff_eq ] ;
    rename_i h; specialize h ( bfract F D r ) o1 K ho1 hK1; aesop;
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ, 0 < L2 ∧ Filter.Tendsto (fun n : ℕ => pval (1 - bfract F D r) K n * (n : ℝ) ^ o2) Filter.atTop (nhds L2) := by
    have := pval_mul_pow_tendsto (1 - bfract F D r) o2 K (by
    exact ho2) (by
    exact ho2 ▸ hK2);
    refine' ⟨ _, _, this ⟩;
    have := oneSub_bfract_leadingCoeff_pos hF D r; simp_all +decide [ HahnSeries.leadingCoeff_eq ] ;
  -- By `pval_add` and `pval_neg`, we have `pval (1 - bfract F D r) K n = 1 - pval (bfract F D r) K n`.
  have h_pval_sub : ∀ n : ℕ, 1 ≤ n → pval (1 - bfract F D r) K n = 1 - pval (bfract F D r) K n := by
    intros n hn
    have h_pval_sub : pval (1 - bfract F D r) K n = pval 1 K n - pval (bfract F D r) K n := by
      convert pval_add 1 ( -bfract F D r ) K n using 1 ; ring;
      rw [ show pval ( -bfract F D r ) K n = -pval ( bfract F D r ) K n from ?_ ] ; ring;
      convert pval_neg ( bfract F D r ) K n using 1;
    rw [ h_pval_sub, pval_one ];
    · linarith [ bfract_order_nonneg F D r ];
    · linarith;
  -- Choose $c$ and $M$ such that $c/n^M \leq L1/2n^{o1}$ and $c/n^M \leq L2/2n^{o2}$.
  obtain ⟨c, hc_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, c / (n : ℝ) ^ (max o1 o2) ≤ L1 / 2 / (n : ℝ) ^ o1 ∧ c / (n : ℝ) ^ (max o1 o2) ≤ L2 / 2 / (n : ℝ) ^ o2 := by
    refine' ⟨ Min.min ( L1 / 2 ) ( L2 / 2 ), _, _ ⟩ <;> norm_num [ hL1.1, hL2.1 ];
    refine' ⟨ 1, fun n hn => ⟨ _, _ ⟩ ⟩ <;> gcongr <;> norm_num [ hn ]; all_goals linarith;
  refine' ⟨ c, max o1 o2, hc_pos, _ ⟩;
  filter_upwards [ hc, hL1.2.eventually ( lt_mem_nhds <| half_lt_self hL1.1 ), hL2.2.eventually ( lt_mem_nhds <| half_lt_self hL2.1 ), Filter.eventually_ge_atTop 1 ] with n hn hn1 hn2 hn3;
  simp_all +decide [ div_le_iff₀, pow_pos ];
  constructor <;> nlinarith [ show ( n : ℝ ) ^ o1 > 0 by positivity, show ( n : ℝ ) ^ o2 > 0 by positivity, mul_div_cancel₀ ( L1 / 2 ) ( by positivity : ( n : ℝ ) ^ o1 ≠ 0 ), mul_div_cancel₀ ( L2 / 2 ) ( by positivity : ( n : ℝ ) ^ o2 ≠ 0 ) ]

/-
**`K`-uniform quantitative non-degeneracy**: the witnesses `c, M` do not depend on the
truncation order `K` (they are determined by the leading coefficients and orders of
`bfract`), so the pinch holds for every sufficiently large `K` with the *same* `c, M`.
-/
theorem bfract_pval_nondeg_unif {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ K : ℤ, (bfract F D r).order ≤ K →
      ((1 : ℚ⸨X⸩) - bfract F D r).order ≤ K → ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M ≤ pval (bfract F D r) K n ∧
          pval (bfract F D r) K n ≤ 1 - c / (n : ℝ) ^ M := by
  -- Set `o1`, `o2`, `L1`, `L2` using `bfract/std Laurent properties (rat验证不扩散于K). Then `intro K`, conclude as in `bfract_pval_nondeg`. Use the same witnesses `c:=min(L1/2,L2/2)`, `M:=max(o1,o2)`.
  obtain ⟨o1, o2, L1, L2, hL1, hL2, ho1, ho2⟩ : ∃ o1 o2 : ℕ, ∃ L1 L2 : ℚ,
      0 < L1 ∧ 0 < L2 ∧
      (bfract F D r).order = o1 ∧
      ((1 : ℚ⸨X⸩) - bfract F D r).order = o2 ∧
      (bfract F D r).leadingCoeff = L1 ∧
      ((1 : ℚ⸨X⸩) - bfract F D r).leadingCoeff = L2 := by
        refine' ⟨ _, _, _, _, _, _, eq_comm.mp ( Int.toNat_of_nonneg <| bfract_order_nonneg F D r ), eq_comm.mp ( Int.toNat_of_nonneg <| oneSub_bfract_order_nonneg F D r ), rfl, rfl ⟩;
        · exact bfract_leadingCoeff_pos hF D r;
        · exact QPCF.oneSub_bfract_leadingCoeff_pos hF D r;
  refine' ⟨ Min.min ( L1 / 2 ) ( L2 / 2 ), Max.max o1 o2, _, _ ⟩ <;> norm_num [ ho1, ho2 ];
  · exact ⟨ hL1, hL2 ⟩;
  · intro K hK1 hK2
    obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, ∀ b : ℕ, a1 ≤ b → pval (bfract F D r) K b * (b : ℝ) ^ o1 ≥ (L1 / 2) := by
      have h_lim : Filter.Tendsto (fun n : ℕ => pval (bfract F D r) K n * (n : ℝ) ^ o1) Filter.atTop (nhds (L1)) := by
        have hcoeff : (bfract F D r).coeff (o1 : ℤ) = L1 := by
          rw [← ho1, ← HahnSeries.leadingCoeff_eq]; exact ho2.2.1
        have htend := pval_mul_pow_tendsto (bfract F D r) o1 K ho1 (ho1 ▸ hK1)
        rw [hcoeff] at htend
        exact htend
      exact Filter.eventually_atTop.mp ( h_lim.eventually ( le_mem_nhds <| half_lt_self <| by positivity ) ) |> fun ⟨ a1, ha1 ⟩ => ⟨ a1, fun n hn => ha1 n hn ⟩
    obtain ⟨a2, ha2⟩ : ∃ a2 : ℕ, ∀ b : ℕ, a2 ≤ b → pval (1 - bfract F D r) K b * (b : ℝ) ^ o2 ≥ (L2 / 2) := by
      have := pval_mul_pow_tendsto (1 - bfract F D r) o2 K (by
      exact ho2.1) hK2
      generalize_proofs at *; (
      have := this.eventually ( le_mem_nhds <| show ( ( 1 - bfract F D r ).coeff ↑o2 : ℝ ) > L2 / 2 from ?_ ) ; ( rcases Filter.eventually_atTop.mp this with ⟨ a2, ha2 ⟩ ; exact ⟨ a2, fun n hn => ha2 n hn ⟩ ; );
      have h_coeff : (1 - bfract F D r).coeff o2 = L2 := by
        rw [← ho2.1, ← HahnSeries.leadingCoeff_eq]; exact ho2.2.2
      generalize_proofs at *; (
      exact h_coeff.symm ▸ by norm_num; linarith [ ( by norm_cast : ( 0 : ℝ ) < L2 ) ] ;))
    use max a1 a2 + 1
    intro b hb
    have h1 : pval (bfract F D r) K b ≥ (L1 / 2) / (b : ℝ) ^ o1 := by
      exact div_le_iff₀ ( pow_pos ( Nat.cast_pos.mpr ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) ) _ ) |>.2 ( ha1 b ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) )
    have h2 : pval (bfract F D r) K b ≤ 1 - (L2 / 2) / (b : ℝ) ^ o2 := by
      have h2 : pval (1 - bfract F D r) K b = 1 - pval (bfract F D r) K b := by
        convert QPCF.pval_add ( 1 : ℚ⸨X⸩ ) ( -bfract F D r ) K b using 1 ; norm_num [ QPCF.pval ] ; ring;
        rw [ pval_neg ];
        rw [ pval_one ] ; ring;
        · linarith;
        · linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ];
      rw [ sub_div', le_div_iff₀ ] <;> nlinarith [ ha2 b ( by linarith [ le_max_right a1 a2 ] ), show ( b : ℝ ) ^ o2 > 0 by exact pow_pos ( Nat.cast_pos.mpr ( by linarith [ le_max_right a1 a2 ] ) ) _ ]
    exact ⟨by
    refine le_trans ?_ h1;
    gcongr <;> norm_num;
    · exact_mod_cast pow_pos ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) _;
    · linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ], by
      refine le_trans h2 ?_;
      gcongr;
      · exact_mod_cast pow_pos ( by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ) _;
      · exact min_le_right _ _;
      · exact_mod_cast by linarith [ Nat.le_max_left a1 a2, Nat.le_max_right a1 a2 ] ;
      · exact le_max_right _ _⟩

/-
Branch Gauss preserves irrationality: `bfract` differs from `F` by an element of
`ℚ(t)` (a Laurent *polynomial* plus a constant), and inversion preserves irrationality.
Mirrors `isRat_of_ogaussG`.
-/
theorem bgauss_not_isRat {F : ℚ⸨X⸩} (hF : ¬ IsRat F) (D r : ℕ) :
    ¬ IsRat (bgauss F D r) := by
  intro h;
  apply hF;
  convert IsRat.add ( IsRat.inv h ) ( isRat_boffset F D r ) using 1;
  simp +decide [ bgauss, bfract_eq_sub ]

/-
For a series with nonnegative `t`-adic order, the polynomial-part value `pvalQ F 0 n`
is just the constant term `F.coeff 0` (no negative-exponent contributions).
-/
theorem pvalQ_zero_of_order_nonneg (F : ℚ⸨X⸩) (h : 0 ≤ F.order) (n : ℕ) :
    pvalQ F 0 n = F.coeff 0 := by
  unfold pvalQ;
  rw [ finsum_eq_single ];
  case a => exact 0;
  · norm_num;
  · intro x hx; by_cases hx' : x ≤ 0 <;> simp +decide [ hx', HahnSeries.coeff_eq_zero_of_lt_order, h ] ;
    exact Or.inl <| HahnSeries.coeff_eq_zero_of_lt_order <| lt_of_lt_of_le ( lt_of_le_of_ne hx' hx ) h

/-
**Key reduction for degree growth.**  For a series of nonnegative order, the branch
fractional part coincides with the ordered fractional part `ofractG` (independently of the
residue data `D, r`): the branch constant is `Int.fract (F.coeff 0)` and the branch
correction is `ocorr F`.
-/
theorem bfract_eq_ofractG_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) (D r : ℕ) :
    bfract F D r = ofractG F := by
  unfold bfract ofractG;
  -- Since `0 ≤ F.order`, `truncLT (0:ℤ) F = 0` and `truncLT (1:ℤ) F = HahnSeries.C (F.coeff 0)`.
  have h_truncLT0 : (HahnSeries.truncLT (0 : ℤ) F) = 0 := by
    ext k
    rw [HahnSeries.coeff_truncLT, HahnSeries.coeff_zero]
    split_ifs with hk
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk h)
    · rfl
  have h_truncLT1 : (HahnSeries.truncLT (1 : ℤ) F) = HahnSeries.C (F.coeff 0) := by
    ext k;
    by_cases hk : k = 0 <;> simp_all +decide [ truncLT ];
    · erw [ HahnSeries.coeff_single ] ; aesop;
    · split_ifs <;> simp_all +decide [ funext_iff, HahnSeries.coeff ];
      · convert h_truncLT0 k ( lt_of_le_of_ne ( by linarith ) hk ) using 1;
        erw [ HahnSeries.coeff_single ] ; aesop;
      · erw [ HahnSeries.coeff_single ] ; aesop;
  -- Substitute `h_truncLT0` and `h_truncLT1` into the definitions of `bconst` and `bcorr`.
  have h_bconst : bconst F D r = Int.fract (F.coeff 0) := by
    exact pvalQ_zero_of_order_nonneg F h ( r % D + D ) ▸ rfl
  have h_bcorr : bcorr F D r ↔ ocorr F := by
    unfold bcorr ocorr; simp +decide [ h_bconst, h_truncLT1 ] ;
    exact fun _ => ⟨ fun h => by linarith [ Int.fract_add_floor ( F.coeff 0 ) ], fun h => by linarith [ Int.fract_add_floor ( F.coeff 0 ) ] ⟩;
  unfold ofloorG;
  rw [ h_truncLT0, h_truncLT1, h_bconst, if_congr h_bcorr rfl rfl ] ; ring;
  rw [ Int.fract ] ; ring;
  grind

theorem bgauss_eq_ogaussG_of_order_nonneg {F : ℚ⸨X⸩} (h : 0 ≤ F.order) (D r : ℕ) :
    bgauss F D r = ogaussG F := by
  rw [bgauss, ogaussG, bfract_eq_ofractG_of_order_nonneg h]

/-
`pval_inv_mul_sub` without the `1 ≤ s` restriction (allows `s = 0`).
-/
theorem pval_inv_mul_sub_gen (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s : ℕ) (hsK : s ≤ K)
    (hord : h.order = (s : ℤ)) :
    BigOpow (fun n => pval (h⁻¹) (K : ℤ) n * pval h (K : ℤ) n - 1) (-((K : ℤ) - s + 1)) := by
  have h_inv_mul_cancel : ∀ᶠ n in atTop, pval (h⁻¹ * h) ((K : ℤ) - s) n = 1 := by
    rw [ inv_mul_cancel₀ hh ];
    refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩;
    convert pval_one _ _ _ _; all_goals linarith;
  have h_mul_sub : BigOpow (fun n => pval (h⁻¹) K n * pval h K n - pval (h⁻¹ * h) ((K : ℤ) - s) n) (-(↑K - ↑s + 1)) := by
    apply QPCF.pval_mul_sub_bigOpow;
    · linarith;
    · rw [ order_laurent_inv ] ; aesop;
      assumption;
    · linarith;
  obtain ⟨ C, hC ⟩ := h_mul_sub;
  exact ⟨ C, by filter_upwards [ hC, h_inv_mul_cancel ] with n hn hn' using by simpa [ hn' ] using hn ⟩

/-
`pval_inv_approx` without the `1 ≤ s` restriction (allows `s = 0`).
-/
theorem pval_inv_approx_gen (h : ℚ⸨X⸩) (hh : h ≠ 0) (K s M' : ℕ) (c : ℝ) (hc : 0 < c)
    (hsK : s ≤ K) (hbud : M' + s ≤ K + 1) (hord : h.order = (s : ℤ))
    (hlow : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M' ≤ pval h (K : ℤ) n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |pval (h⁻¹) (K : ℤ) n - (pval h (K : ℤ) n)⁻¹| ≤ C / (n : ℝ) ^ (K - s + 1 - M') := by
  -- Use pval_inv_mul_sub_gen to bound the difference.
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ n : ℕ in atTop, |pval h⁻¹ K n * pval h K n - 1| ≤ C' * (n : ℝ) ^ (-(K - s + 1 : ℤ)) := by
    convert pval_inv_mul_sub_gen h hh K s hsK hord using 1;
  -- Use hlow to bound the denominator.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |pval h⁻¹ K n - (pval h K n)⁻¹| ≤ C * (n : ℝ) ^ (-(K - s + 1 : ℤ)) / (c / (n : ℝ) ^ M') := by
    use C';
    filter_upwards [ hlow, hC', Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
    rw [ abs_le ] at *;
    field_simp at *;
    constructor <;> nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity, show ( 0 : ℝ ) < pval h ( K : ℤ ) n by nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity ], mul_div_cancel₀ 1 ( show ( pval h ( K : ℤ ) n : ℝ ) ≠ 0 by nlinarith [ show ( 0 : ℝ ) < n ^ M' by positivity ] ) ];
  refine' ⟨ |C| / c, _, _ ⟩ <;> norm_num at *;
  · positivity;
  · obtain ⟨ a, ha ⟩ := hC; use a + 1; intros n hn; convert le_trans ( ha n ( by linarith ) ) _ using 1; norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_add₀, zpow_sub₀, hc.ne' ] ;
    convert mul_le_mul_of_nonneg_right ( le_abs_self C ) ( show 0 ≤ c⁻¹ * ( n ^ ( K - s + 1 - M' ) : ℝ ) ⁻¹ by positivity ) using 1 ; group;
    rw [ show ( -1 + ( s - K : ℤ ) ) = - ( 1 + ( K - s ) ) by ring, show ( - ( 1 + ( K - s ) - M' : ℕ ) : ℤ ) = - ( 1 + ( K - s ) ) + M' by omega ] ; norm_num [ zpow_add₀, show n ≠ 0 by linarith ] ; ring;

/-! ## §B.  The branch tower

A **branch datum** is a refining modulus schedule `Ds` together with a coherent residue
thread `b`; the tower iterates the branch Gauss map along it.  (A coherent thread is the
elementary presentation of a point of `Ẑ`; no profinite machinery is needed.) -/

/-- The **branch Gauss tower**: depth-`m` iterate of the branch Gauss map along a
modulus schedule `Ds` and residue thread `b`.  This is the paper's Construction 2.5
made honest: at depth `m` the floor is taken on the class `b m mod Ds m`. -/
noncomputable def btower (L : ℚ⸨X⸩) (Ds b : ℕ → ℕ) : ℕ → ℚ⸨X⸩
  | 0 => L
  | (m + 1) => bgauss (btower L Ds b m) (Ds m) (b m)

/-- A **branch datum** for `L`: a refining modulus schedule, a coherent residue thread
(the elementary presentation of a point of `Ẑ`), and per-depth floor periods for the
tower.  Existence, adapted to any infinite set, is O11 (`exists_adapted_branch`). -/
structure BranchDatum (L : ℚ⸨X⸩) where
  Ds : ℕ → ℕ
  b : ℕ → ℕ
  hDpos : ∀ m, 0 < Ds m
  hdvd : ∀ m, Ds m ∣ Ds (m + 1)
  hcoh : ∀ m, b (m + 1) ≡ b m [MOD Ds m]
  hper : ∀ m, IsFloorPeriod (btower L Ds b m) (Ds m)

/-
Poincaré value of a series with a genuine pole (negative order) and positive leading
coefficient tends to `+∞`.
-/
theorem pval_tendsto_atTop (g : ℚ⸨X⸩) (K : ℤ) (hne : g ≠ 0) (hord : g.order < 0)
    (hK : g.order ≤ K) (hlead : 0 < g.leadingCoeff) :
    Filter.Tendsto (fun n : ℕ => pval g K n) atTop atTop := by
  -- Let `s : ℕ :=j (-g.order).toNat`, so `g.order = -(s:ℤ)` and `1 ≤ s` (since `g.order < 0`).
  set s := (-g.order).toNat with hs_def
  have hs_pos : 1 ≤ s := by
    grind
  have hord_s : g.order = -(s : ℤ) := by
    grind +splitImp;
  -- Claim: `Tendsto (fun n => pval g K n * (n:ℝ)^(-(s:ℤ))) atTop (nhds (g.coeff (-(s:ℤ))))`.
  have h_tendsto : Filter.Tendsto (fun n : ℕ => pval g K n * (n : ℝ) ^ (-(s : ℤ))) Filter.atTop (nhds (g.coeff (-(s : ℤ)))) := by
    have h_tendsto : ∀ k ∈ Finset.Icc g.order K, k ≠ g.order → Filter.Tendsto (fun n : ℕ => (g.coeff k : ℝ) * (n : ℝ) ^ (-k - s : ℤ)) Filter.atTop (nhds 0) := by
      intros k hk hk_ne
      have h_exp : -k - s < 0 := by
        cases lt_or_gt_of_ne hk_ne <;> linarith [ Finset.mem_Icc.mp hk ];
      convert tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero h_exp |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ) using 2 ; norm_num;
      all_goals infer_instance;
    have h_tendsto_sum : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc g.order K, (g.coeff k : ℝ) * (n : ℝ) ^ (-k - s : ℤ)) Filter.atTop (nhds (∑ k ∈ Finset.Icc g.order K, if k = g.order then (g.coeff (-(s : ℤ)) : ℝ) else 0)) := by
      refine' tendsto_finset_sum _ _;
      intro k hk; split_ifs <;> simp_all +singlePass ;
    convert h_tendsto_sum.congr' _ using 2;
    · simp +decide [ Finset.sum_ite, hord_s ];
      exact fun h => False.elim <| h.not_ge <| by linarith;
    · filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn;
      rw [ pval_eq_finset_sum ];
      rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_congr rfl fun _ _ => by rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring;
  -- Then `pval g K n = (pval g K n * (n:ℝ)^(-(s:ℤ))) * (n:ℝ)^(s:ℤ)`.
  have h_eq : ∀ n : ℕ, n > 0 → pval g K n = (pval g K n * (n : ℝ) ^ (-(s : ℤ))) * (n : ℝ) ^ (s : ℤ) := by
    intro n hn; norm_num [ mul_assoc, zpow_neg, hn.ne' ] ;
  -- Since `g.coeff (-(s:ℤ)) = g.leadingCoeff > 0`, the first factor tends to a positive limit.
  have h_pos : 0 < g.coeff (-(s : ℤ)) := by
    grind +suggestions;
  rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ h_eq n hn ] ) ];
  apply Filter.Tendsto.pos_mul_atTop;
  exacts [ show 0 < ( g.coeff ( -s : ℤ ) : ℝ ) by exact_mod_cast h_pos, h_tendsto, by exact Filter.tendsto_pow_atTop ( by positivity ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop ]

/-! ## Filter-relativized stability chain (for O6)

The stability chain of `FormalStabilityI.lean` is stated over `atTop`.  For the
class-restricted bridge O6 we need the same statements over an arbitrary subfilter
`l ≤ atTop` (concretely `atTop ⊓ 𝓟 S`).  The proofs are the `atTop` proofs with every
internal `∀ᶠ … in atTop` fact pushed to `l` via `hl.eventually`. -/

theorem floor_stability_on (l : Filter ℕ) (hl : l ≤ atTop) (x y : ℕ → ℝ) (N M : ℕ)
    (c C : ℝ) (hc : 0 < c) (hMN : M < N)
    (hclose : ∀ᶠ n : ℕ in l, |x n - y n| ≤ C / (n : ℝ) ^ N)
    (hdist : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M ≤ Int.fract (y n) ∧ Int.fract (y n) ≤ 1 - c / (n : ℝ) ^ M) :
    ∀ᶠ n : ℕ in l, ⌊x n⌋ = ⌊y n⌋ := by
  -- By assumption, $C/(n:ℝ)^N < c/(n:ℝ)^M$ for $n$ large (apply `Filter.Tendsto` then `filter_upwards`).
  have h_bound : ∀ᶠ n in atTop, C / (n : ℝ) ^ N < c / (n : ℝ) ^ M := by
    have h_bound : Filter.Tendsto (fun n : ℝ => C / n ^ N / (c / n ^ M)) Filter.atTop (nhds 0) := by
      -- We can simplify the expression inside the limit.
      suffices h_simp : Filter.Tendsto (fun n : ℝ => C * n ^ (M - N : ℤ) / c) Filter.atTop (nhds 0) by
        refine h_simp.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, zpow_sub₀, hn.ne' ] );
      simpa using Filter.Tendsto.div_const ( tendsto_const_nhds.mul ( tendsto_zpow_atTop_zero ( by linarith : ( M : ℤ ) - N < 0 ) ) ) c;
    filter_upwards [ h_bound.eventually ( gt_mem_nhds zero_lt_one ), Filter.eventually_gt_atTop 0 ] with n hn hn' using by rw [ div_lt_one ( by positivity ) ] at hn; linarith;
  filter_upwards [ hclose, hdist, hl ( h_bound.natCast_atTop ) ] with n hn hn' hn'' ; rw [ Int.floor_eq_iff ] ; constructor <;> linarith [ abs_le.mp hn, Int.fract_add_floor ( y n ), Int.fract_nonneg ( y n ), Int.fract_lt_one ( y n ), hn'.1, hn'.2 ]

theorem inversion_stability_on (l : Filter ℕ) (hl : l ≤ atTop) (x A : ℕ → ℝ)
    (a b : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hne : ∀ᶠ n : ℕ in l, A n ≠ 0)
    (hclose : ∀ᶠ n : ℕ in l, |x n - A n| ≤ C / (n : ℝ) ^ a)
    (hlow : ∀ᶠ n : ℕ in l, c / (n : ℝ) ^ b ≤ |A n|)
    (hab : 2 * b < a) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ᶠ n : ℕ in l, |1 / x n - 1 / A n| ≤ C' * (n : ℝ) ^ (2 * b - a : ℤ) := by
  -- Choose $C' = 2C/c^2$.
  use 2 * C / c ^ 2;
  refine' ⟨ by positivity, _ ⟩;
  -- Choose $N$ such that for all $n \geq N$, $C / n^a \leq (c / 2) / n^b$.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, C / (n : ℝ) ^ a ≤ (c / 2) / (n : ℝ) ^ b := by
    have h_eventually : Filter.Tendsto (fun n : ℕ => C / (n : ℝ) ^ a / ((c / 2) / (n : ℝ) ^ b)) Filter.atTop (nhds 0) := by
      field_simp;
      -- Simplify the expression inside the limit.
      suffices h_simp : Filter.Tendsto (fun n : ℕ => (C * 2 / c) * (n : ℝ) ^ (b - a : ℝ)) Filter.atTop (nhds 0) by
        refine h_simp.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; rw [ Real.rpow_sub ( by positivity ) ] ; norm_cast ; ring );
      simpa using tendsto_const_nhds.mul ( tendsto_rpow_neg_atTop ( by linarith [ ( by norm_cast : ( 2 : ℝ ) * b < a ) ] : 0 < ( a : ℝ ) - b ) |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop );
    have := h_eventually.eventually ( gt_mem_nhds zero_lt_one );
    rw [ Filter.eventually_atTop ] at this; rcases this with ⟨ N, hN ⟩ ; exact ⟨ N + 1, fun n hn => by have := hN n ( by linarith ) ; rw [ div_lt_one ( by exact div_pos ( by positivity ) ( by norm_cast; exact pow_pos ( by linarith ) _ ) ) ] at this; linarith ⟩ ;
  filter_upwards [ hne, hclose, hlow, hl ( Filter.eventually_ge_atTop N ), hl ( Filter.eventually_gt_atTop 0 ) ] with n hn hn' hn'' hn''' hn'''';
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|1/x n - 1/A n|$.
  have h_bound : |1 / x n - 1 / A n| ≤ |x n - A n| / (|A n| * |x n|) := by
    by_cases h : x n = 0 <;> simp_all +decide [ abs_div, abs_mul, div_sub_div ];
    · grind +revert;
    · rw [ inv_sub_inv, abs_div ] <;> try positivity;
      rw [ abs_sub_comm, abs_mul, mul_comm ];
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|x n|$.
  have h_bound_x : |x n| ≥ c / (2 * (n : ℝ) ^ b) := by
    have h_bound_x : |x n| ≥ |A n| - |x n - A n| := by
      cases abs_cases ( x n - A n ) <;> cases abs_cases ( x n ) <;> cases abs_cases ( A n ) <;> linarith;
    ring_nf at *; linarith [ hN n hn''' ] ;
  -- Using the bounds on $|x n - A n|$ and $|A n|$, we can derive the bound on $|1/x n - 1/A n|$.
  have h_bound_final : |1 / x n - 1 / A n| ≤ (C / (n : ℝ) ^ a) / ((c / (n : ℝ) ^ b) * (c / (2 * (n : ℝ) ^ b))) := by
    refine le_trans h_bound ?_;
    gcongr;
  convert h_bound_final using 1 ; norm_num [ zpow_sub₀, hn'''' |> ne_of_gt ] ; ring;
  norm_cast ; norm_num ; ring

theorem bridge_step_on (l : Filter ℕ) (hl : l ≤ atTop) (r A : ℕ → ℝ) (N M : ℕ)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (h2 : 2 * M < N)
    (hclose : ∀ᶠ n : ℕ in l, |r n - A n| ≤ C / (n : ℝ) ^ N)
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M ≤ Int.fract (A n) ∧ Int.fract (A n) ≤ 1 - c / (n : ℝ) ^ M) :
    (∀ᶠ n : ℕ in l, ⌊r n⌋ = ⌊A n⌋) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l,
        |(Int.fract (r n))⁻¹ - (Int.fract (A n))⁻¹| ≤ C' / (n : ℝ) ^ (N - 2 * M) := by
  have := @inversion_stability_on l hl;
  refine' ⟨ _, _ ⟩;
  · apply floor_stability_on l hl r A N M c C hc (by linarith) hclose hnondeg;
  · convert this ( fun n => Int.fract ( r n ) ) ( fun n => Int.fract ( A n ) ) ( N : ℕ ) ( M : ℕ ) c C hc hC _ _ _ h2 using 1;
    · ext; simp +decide [ div_eq_mul_inv, zpow_sub₀, show N ≥ 2 * M by linarith ] ;
      intro _; congr! 2; rw [ ← zpow_natCast, ← zpow_neg ] ; rw [ Nat.cast_sub ( by linarith ) ] ; ring;
      norm_cast;
    · filter_upwards [ hnondeg, hl ( Filter.eventually_gt_atTop 0 ) ] with n hn hn' using ne_of_gt ( lt_of_lt_of_le ( by positivity ) hn.1 );
    · filter_upwards [ hclose, hnondeg, hl ( Filter.eventually_gt_atTop 0 ), floor_stability_on l hl r A N M c C hc ( by linarith ) hclose hnondeg ] with n hn hn' hn'' hn''';
      convert hn using 1;
      rw [ Int.fract, Int.fract, hn''' ] ; ring;
    · filter_upwards [ hnondeg ] with n hn using le_trans hn.1 ( le_abs_self _ )

theorem formal_stability_i_err_on (l : Filter ℕ) (hl : l ≤ atTop) (a A0 : ℕ → ℝ)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in l, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l,
      |realGaussIter m (a n) - realGaussIter m (A0 n)| ≤ C' / (n : ℝ) ^ Nsched m := by
  intro m hm
  induction' m with m ih;
  · exact ⟨ C, hC, hclose0 ⟩;
  · obtain ⟨ C', hC', hC'' ⟩ := ih ( Nat.le_of_succ_le hm );
    obtain ⟨ C'', hC'', hC''' ⟩ := bridge_step_on l hl ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c C' hc hC' ( by linarith [ hbud m ( Nat.le_of_succ_le hm ) ] ) hC'' ( hnondeg m ( Nat.le_of_succ_le hm ) );
    refine' ⟨ hC'', hC'''.1, _ ⟩;
    filter_upwards [ hC'''.2, show ∀ᶠ n in l, 1 ≤ n from by
                                exact hl ( Filter.eventually_ge_atTop 1 ) ] with n hn hn';
    refine' le_trans _ ( hn.trans _ );
    · rw [ realGaussIter_succ_fract, realGaussIter_succ_fract ];
    · gcongr;
      · linarith;
      · norm_cast;
      · exact le_tsub_of_add_le_left ( by linarith [ hsched m ( Nat.lt_of_succ_le hm ) ] )

theorem formal_stability_i_on (l : Filter ℕ) (hl : l ≤ atTop) (a A0 : ℕ → ℝ)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hclose0 : ∀ᶠ n : ℕ in l, |a n - A0 n| ≤ C / (n : ℝ) ^ Nsched 0)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (A0 n)) ∧
        Int.fract (realGaussIter m (A0 n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in l, realPQ m (a n) = (⌊realGaussIter m (A0 n)⌋ : ℝ) := by
  intro m hm;
  obtain ⟨Cm, hCm, herr⟩ := formal_stability_i_err_on l hl a A0 D M Nsched c C hc hC hbud hsched hclose0 hnondeg m hm;
  convert bridge_step_on l hl ( fun n => realGaussIter m ( a n ) ) ( fun n => realGaussIter m ( A0 n ) ) ( Nsched m ) ( M m ) c Cm hc hCm ( hbud m hm ) herr ( hnondeg m hm ) |> And.left using 1;
  ext n; simp +decide [ realPQ ] ;

namespace BranchDatum

variable {L : ℚ⸨X⸩} (β : BranchDatum L)

/-- The tower of a branch datum. -/
noncomputable def tower (m : ℕ) : ℚ⸨X⸩ := btower L β.Ds β.b m

/-
Tower irrationality (from `bgauss_not_isRat` by induction).
-/
theorem tower_not_isRat (hL : ¬ IsRat L) (m : ℕ) : ¬ IsRat (β.tower m) := by
  -- We proceed by induction on `m`.
  induction' m with m ih;
  · exact hL;
  · exact bgauss_not_isRat ih _ _

/-- Depth `m` is a **pole depth**: the depth-`m` branch formal partial quotient has
positive degree. -/
def PoleDepth (m : ℕ) : Prop := (β.tower m).order < 0

/-! ### Branch tracking infrastructure -/

/-- The branch formal fractional part at depth `m`. -/
noncomputable def bfr (m : ℕ) : ℚ⸨X⸩ := bfract (β.tower m) (β.Ds m) (β.b m)

/-- The branch formal floor (as a Laurent series) at depth `m`. -/
noncomputable def bfl (m : ℕ) : ℚ⸨X⸩ := boffset (β.tower m) (β.Ds m) (β.b m)

theorem tower_succ_bfr (m : ℕ) : β.tower (m + 1) = (β.bfr m)⁻¹ := rfl

theorem tower_eq_bfl_add_bfr (m : ℕ) : β.tower m = β.bfl m + β.bfr m := by
  rw [bfl, bfr, bfract_eq_sub]; ring

theorem pval_tower_split (m : ℕ) (K : ℤ) (n : ℕ) :
    pval (β.tower m) K n = pval (β.bfl m) K n + pval (β.bfr m) K n := by
  rw [← pval_add, ← tower_eq_bfl_add_bfr]

/-
Divisibility of the moduli schedule: `Ds m ∣ Ds J` for `m ≤ J`.
-/
theorem Ds_dvd_of_le {m J : ℕ} (hm : m ≤ J) : β.Ds m ∣ β.Ds J := by
  induction' hm with J hJ ih;
  · norm_num;
  · exact dvd_trans ih ( β.hdvd J )

/-
The level-`J` class is contained in the level-`m` class for `m ≤ J`.
-/
theorem class_subset {m J : ℕ} (hm : m ≤ J) {n : ℕ} (h : n ≡ β.b J [MOD β.Ds J]) :
    n ≡ β.b m [MOD β.Ds m] := by
  refine' h.of_dvd ( β.Ds_dvd_of_le hm ) |> Nat.ModEq.trans <| _;
  have h_ind : ∀ k, m ≤ k → k ≤ J → β.b k ≡ β.b m [MOD β.Ds m] := by
    intro k hk₁ hk₂; induction hk₁ <;> simp_all +decide [ Nat.ModEq ] ;
    rename_i k hk₁ hk₂;
    exact Eq.trans ( Nat.ModEq.of_dvd ( β.Ds_dvd_of_le hk₁ ) ( β.hcoh k ) ) ( by solve_by_elim [ Nat.le_of_lt ] );
  exact h_ind J hm le_rfl

/-
The Poincaré value of the branch floor series equals the branch floor value
`bfloorVal` (eventually, for `n ≥ 1`, any truncation order `K ≥ 0`).
-/
theorem pval_bfl_eq_bfloorVal (m : ℕ) (K : ℤ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, pval (β.bfl m) K n = (bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℝ) := by
  refine' Filter.eventually_atTop.mpr ⟨ 1, fun n hn => _ ⟩ ; simp +decide [ bfl, boffset, bfloorVal ] ; ring;
  -- The pval of the constant term is just the constant itself.
  have h_const : ∀ (c : ℚ), pval (HahnSeries.C (c : ℚ)) K n = c := by
    intro c; exact (by
    convert pval_eq_finset_sum ( HahnSeries.C c ) K n using 1;
    rw [ Finset.sum_eq_single 0 ] <;> norm_num;
    · erw [ HahnSeries.coeff_single ] ; norm_num;
    · intro b hb₁ hb₂ hb₃; erw [ HahnSeries.coeff_single ] ; aesop;
    · grind +suggestions);
  have h_trunc : pval (truncLT (1 : ℤ) (β.tower m)) K n = pval (β.tower m) 0 n := by
    unfold pval; simp +decide [ Finset.sum_ite ] ;
    rw [ ← finsum_congr fun k => ?_ ];
    by_cases hk : k ≤ 0 <;> by_cases hk' : k ≤ K <;> simp +decide [ hk, hk' ];
    · grind;
    · linarith;
    · exact Or.inl fun h => False.elim <| hk <| by linarith;
  convert congr_arg₂ ( · + · ) h_trunc ( congr_arg Neg.neg ( h_const ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) ) using 1;
  · convert pval_add ( ( truncLT 1 ) ( β.tower m ) ) ( -C ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) K n using 1 ; norm_num [ pval_neg ];
    · rw [ sub_eq_add_neg ];
    · rw [ pval_neg ];
  · rw [ pvalQ_cast ] ; norm_num ; ring

/-
Branch floor value is integer on the level-`J` class, for `m ≤ J`.
-/
theorem bfl_pval_int_on_class {m J : ℕ} (hm : m ≤ J) (K : ℤ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
      ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, pval (β.bfl m) K n = bfloorVal (β.tower m) (β.Ds m) (β.b m) n := by
    exact Filter.eventually_atTop.mp ( pval_bfl_eq_bfloorVal β m K hK );
  filter_upwards [ Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1 ] with n hn₁ hn₂;
  intro hclass
  obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper m) (β.b m) hn₂ (class_subset β hm hclass);
  exact ⟨ z, mod_cast hN n hn₁ ▸ hz ▸ rfl ⟩

/-
Branch analog of `int_fract_pval_gaussIter`: on the class, the real fractional part of
the evaluated branch complete quotient equals the branch fractional value.
-/
theorem branch_int_fract (l : Filter ℕ) (hl : l ≤ atTop) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) K n) = pval (β.bfr m) K n := by
  filter_upwards [ ‹∀ᶠ n : ℕ in l, ∃ z : ℤ, pval ( β.bfl m ) K n = ( z : ℝ ) ›, ‹∀ᶠ n : ℕ in l, c / ( n : ℝ ) ^ M' ≤ pval ( β.bfr m ) K n ∧ pval ( β.bfr m ) K n ≤ 1 - c / ( n : ℝ ) ^ M' ›, hl ( Filter.eventually_gt_atTop 0 ) ] with n ⟨ z, hz ⟩ hnd hn ; simp_all +decide;
  rw [ pval_tower_split, hz, Int.fract_eq_iff ];
  exact ⟨ le_trans ( by positivity ) hnd.1, lt_of_le_of_lt hnd.2 ( sub_lt_self _ ( by positivity ) ), z, by ring ⟩

/-
Branch analog of `pval_dist_int`.
-/
theorem branch_dist_int (l : Filter ℕ) (hl : l ≤ atTop) (m : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M' : ℕ)
    (hint : ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) K n = (z : ℝ))
    (hnondeg : ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M') :
    ∀ᶠ n : ℕ in l,
      c / (n : ℝ) ^ M' ≤ Int.fract (pval (β.tower m) K n) ∧
        Int.fract (pval (β.tower m) K n) ≤ 1 - c / (n : ℝ) ^ M' := by
  filter_upwards [ branch_int_fract β l hl m K c hc M' ‹_› ‹_›, hnondeg ] with n hn hn' ; aesop

/-
**Branch commutation bridge** (branch analog of `real_tracks_formal`, over a subfilter
`l ≤ atTop`).  With `r n = pval L K n` the truncation itself, the real Gauss iteration
tracks the branch formal complete quotient `β.tower m`, with error `O(n^{-q m})`.
-/
theorem branch_track_err (l : Filter ℕ) (hl : l ≤ atTop)
    (K : ℕ) (D : ℕ) (M s q : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hne : ∀ m < D, β.bfr m ≠ 0)
    (hs : ∀ m < D, (β.bfr m).order = (s m : ℤ))
    (hsK : ∀ m < D, s m ≤ K)
    (hq : ∀ m ≤ D, 2 * M m < q m)
    (hqstep : ∀ m < D, q (m + 1) + 2 * M m ≤ q m)
    (hqK : ∀ m < D, q (m + 1) + s m + M m ≤ K + 1)
    (hint : ∀ m ≤ D, ∀ᶠ n : ℕ in l, ∃ z : ℤ, pval (β.bfl m) (K : ℤ) n = (z : ℝ))
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ^ M m ≤ pval (β.bfr m) (K : ℤ) n ∧
        pval (β.bfr m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in l,
      |realGaussIter m (pval L (K : ℤ) n) - pval (β.tower m) (K : ℤ) n| ≤ C / (n : ℝ) ^ q m := by
  intro m hm;
  induction' m with m ih generalizing K c;
  · use 0; simp [realGaussIter];
    exact Filter.Eventually.of_forall fun n => sub_eq_zero_of_eq <| by rw [ show β.tower 0 = L from rfl ] ;
  · obtain ⟨ C, hC₀, hC ⟩ := ih K c hc hsK hqK ‹_› hnondeg ( Nat.le_of_succ_le hm );
    -- Apply the bridge step to get the bound for the next step.
    obtain ⟨C', hC'₀, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in l, |(Int.fract (realGaussIter m (pval L K n)))⁻¹ - (Int.fract (pval (β.tower m) K n))⁻¹| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) := by
      apply bridge_step_on l hl (fun n => realGaussIter m (pval L K n)) (fun n => pval (β.tower m) K n) (q m) (M m) c C hc hC₀ (hq m (Nat.le_of_succ_le hm)) hC (by
      apply branch_dist_int;
      · assumption;
      · exact hc;
      · exact ‹∀ m ≤ D, ∀ᶠ n in l, ∃ z : ℤ, pval ( β.bfl m ) ( K : ℤ ) n = ( z : ℝ ) › m ( Nat.le_of_succ_le hm );
      · exact Filter.Eventually.filter_mono hl ( hnondeg m ( Nat.le_of_succ_le hm ) )) |>.2;
    obtain ⟨C'', hC''₀, hC''⟩ : ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ᶠ n : ℕ in atTop, |pval (β.tower (m + 1)) K n - (pval (β.bfr m) K n)⁻¹| ≤ C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
      convert pval_inv_approx_gen ( β.bfr m ) ( hne m ( Nat.lt_of_succ_le hm ) ) K ( s m ) ( M m ) c hc ( hsK m ( Nat.lt_of_succ_le hm ) ) ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ) ] ) ( hs m ( Nat.lt_of_succ_le hm ) ) ( hnondeg m ( Nat.le_of_succ_le hm ) |> Filter.Eventually.mono <| fun n hn => hn.1 ) using 1;
    have h_combined : ∀ᶠ n : ℕ in l, |realGaussIter (m + 1) (pval L K n) - pval (β.tower (m + 1)) K n| ≤ C' / (n : ℝ) ^ (q m - 2 * M m) + C'' / (n : ℝ) ^ (K - s m + 1 - M m) := by
      have h_combined : ∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) K n) = pval (β.bfr m) K n := by
        apply branch_int_fract;
        exact hl;
        exact hc;
        grind;
        exact Filter.Eventually.filter_mono hl ( hnondeg m ( Nat.le_of_succ_le hm ) );
      filter_upwards [ hC', h_combined, hl hC'' ] with n hn hn' hn'' using by rw [ realGaussIter_succ_fract ] ; exact abs_sub_le_iff.mpr ⟨ by linarith [ abs_le.mp hn, abs_le.mp hn'', show ( Int.fract ( pval ( β.tower m ) K n ) ) ⁻¹ = ( pval ( β.bfr m ) K n ) ⁻¹ from by rw [ hn' ] ], by linarith [ abs_le.mp hn, abs_le.mp hn'', show ( Int.fract ( pval ( β.tower m ) K n ) ) ⁻¹ = ( pval ( β.bfr m ) K n ) ⁻¹ from by rw [ hn' ] ] ⟩ ;
    refine' ⟨ C' + C'', add_nonneg hC'₀ hC''₀, h_combined.mp _ ⟩;
    filter_upwards [ hl ( Filter.eventually_gt_atTop 0 ) ] with n hn;
    rw [ add_div ];
    gcongr;
    · exact_mod_cast hn;
    · grind;
    · exact_mod_cast hn;
    · exact le_tsub_of_add_le_left ( by linarith [ hqK m ( Nat.lt_of_succ_le hm ), Nat.sub_add_cancel ( show s m ≤ K from hsK m ( Nat.lt_of_succ_le hm ) ) ] )

/-
Packaged non-degeneracy for the branch tower up to depth `J`: a single constant `c`,
per-depth exponents `M` and orders `s`, and a threshold `K₀` bounding all relevant orders,
such that the branch fractional values are pinched into `(0,1)` for every `K ≥ K₀`.
-/
theorem branch_nondeg_unif_m (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (c : ℝ) (M s : ℕ → ℕ) (K₀ : ℕ), 0 < c ∧ (∀ m ≤ J, β.bfr m ≠ 0) ∧
      (∀ m ≤ J, (β.bfr m).order = (s m : ℤ)) ∧ (∀ m ≤ J, s m ≤ K₀) ∧
      (∀ m ≤ J, ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ (K₀ : ℤ)) ∧
      ∀ K : ℤ, (K₀ : ℤ) ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ M m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M m := by
  obtain ⟨c, M, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ m ≤ J, ∃ M_m : ℕ, ∀ K : ℤ, (β.bfr m).order ≤ K → ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ K → ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ M_m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c / (n : ℝ) ^ M_m := by
    have h_min : ∀ m ≤ J, ∃ c_m > 0, ∃ M_m : ℕ, ∀ K : ℤ, (β.bfr m).order ≤ K → ((1 : ℚ⸨X⸩) - β.bfr m).order ≤ K → ∀ᶠ n : ℕ in atTop, c_m / (n : ℝ) ^ M_m ≤ pval (β.bfr m) K n ∧ pval (β.bfr m) K n ≤ 1 - c_m / (n : ℝ) ^ M_m := by
      intro m hm; have := bfract_pval_nondeg_unif ( β.tower_not_isRat hL m ) ( β.Ds m ) ( β.b m ) ; aesop;
    choose! c hc M hM using h_min;
    -- Let $c$ be the minimum of the $c_m$ values.
    obtain ⟨c_min, hc_min⟩ : ∃ c_min > 0, ∀ m ≤ J, c_min ≤ c m := by
      have h_min : ∃ m ∈ Finset.range (J + 1), ∀ n ∈ Finset.range (J + 1), c m ≤ c n := by
        exact Finset.exists_min_image _ _ ⟨ _, Finset.mem_range.mpr ( Nat.succ_pos _ ) ⟩;
      exact ⟨ c h_min.choose, hc _ ( Finset.mem_range_succ_iff.mp h_min.choose_spec.1 ), fun m hm => h_min.choose_spec.2 _ ( Finset.mem_range_succ_iff.mpr hm ) ⟩;
    refine' ⟨ c_min, hc_min.1, fun m hm => ⟨ M m, fun K hK₁ hK₂ => _ ⟩ ⟩;
    filter_upwards [ hM m hm K hK₁ hK₂ ] with n hn using ⟨ by exact le_trans ( by gcongr ; linarith [ hc_min.2 m hm ] ) hn.1, by exact le_trans hn.2 ( by gcongr ; linarith [ hc_min.2 m hm ] ) ⟩;
  choose! M' hM' using hc;
  refine' ⟨ c, M', fun m => Int.toNat ( order ( β.bfr m ) ), ( Finset.sup ( Finset.range ( J + 1 ) ) fun m => max ( Int.toNat ( order ( β.bfr m ) ) ) ( Int.toNat ( order ( 1 - β.bfr m ) ) ) ), M, _, _, _, _, _ ⟩;
  · exact fun m hm => bfract_ne_zero ( β.tower_not_isRat hL m ) _ _;
  · exact fun m hm => Eq.symm ( Int.toNat_of_nonneg ( bfract_order_nonneg _ _ _ ) );
  · exact fun m hm => le_trans ( le_max_left _ _ ) ( Finset.le_sup ( f := fun m => max ( Int.toNat ( order ( β.bfr m ) ) ) ( Int.toNat ( order ( 1 - β.bfr m ) ) ) ) ( Finset.mem_range.mpr ( Nat.lt_succ_of_le hm ) ) );
  · intro m hm; refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup ( f := fun m => max ( order ( β.bfr m ) |> Int.toNat ) ( 1 - β.bfr m |> order |> Int.toNat ) ) <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm ) ; simp +decide [ Int.toNat_of_nonneg ] ;
  · intro K hK m hm; specialize hM' m hm K; simp_all +decide [ Finset.sup_le_iff ] ;
    refine' hM' _ _;
    · refine' le_trans _ hK;
      refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm );
      exact le_trans ( Int.self_le_toNat _ ) ( Int.ofNat_le.mpr ( le_max_left _ _ ) );
    · refine' le_trans _ hK;
      refine' le_trans _ ( Int.ofNat_le.mpr <| Finset.le_sup <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hm );
      grind +qlia

/-
Packaged setup for O5/O7: uniform `M, c, K₀` such that, on the class, the branch
fractional value is pinched, the branch floor value is integral, and the real Gauss iterate
tracks the branch complete quotient with error `≤ C/n^(M m + 1)`.
-/
theorem branch_track_class (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧
      (∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        c / (n : ℝ) ^ M m ≤ pval (β.bfr m) (K : ℤ) n ∧
          pval (β.bfr m) (K : ℤ) n ≤ 1 - c / (n : ℝ) ^ M m) ∧
      (∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        ∃ z : ℤ, pval (β.bfl m) (K : ℤ) n = (z : ℝ)) ∧
      ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        n ≡ β.b J [MOD β.Ds J] →
          |realGaussIter m (pval L (K : ℤ) n) - pval (β.tower m) (K : ℤ) n|
            ≤ C / (n : ℝ) ^ (M m + 1) := by
  obtain ⟨c, M, s, K₀', hc, hne, hs, hsK0, hone, hnd⟩ := branch_nondeg_unif_m β hL J;
  refine' ⟨ M, c, K₀' + ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) ) + 1, hc, _, _, _ ⟩;
  · intro K hK m hm; specialize hnd K ( by linarith [ Nat.zero_le ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) ) ] ) m hm; exact hnd.mono fun n hn hn' => hn;
  · intro K hK m hm; have := bfl_pval_int_on_class β ( by linarith : m ≤ J ) ( K : ℤ ) ( by linarith ) ; aesop;
  · intro K hK m hm
    obtain ⟨C, hC⟩ := branch_track_err β (atTop ⊓ 𝓟 {n | n ≡ β.b J [MOD β.Ds J]}) (by
    exact inf_le_left) K J M s (fun m => (∑ i ∈ Finset.Icc m J, (2 * M i + s i)) + 1) c hc (fun m h => hne m h.le) (fun m h => hs m h.le) (fun m h => by
      linarith [ hsK0 m ( by linarith ), Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_range.mpr ( by linarith : m < J + 1 ) ) ]) (fun m h => by
      exact Nat.lt_succ_of_le ( Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, h ⟩ ) |> le_trans ( by linarith ) )) (fun m h => by
      simp +arith +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ];
      rw [ Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; norm_num) (fun m h => by
      have h_sum : ∑ i ∈ Finset.Icc (m + 1) J, (2 * M i + s i) + s m + M m ≤ ∑ i ∈ Finset.range (J + 1), (2 * M i + s i) := by
        erw [ Finset.sum_Ico_eq_sum_range ];
        rw [ ← Finset.sum_range_add_sum_Ico _ ( by linarith : m + 1 ≤ J + 1 ) ];
        rw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ add_comm, add_left_comm, add_assoc ];
        simp +arith +decide [ Finset.sum_range_succ ];
      grind) (fun m hm => by
      have := bfl_pval_int_on_class β hm ( K : ℤ ) ( by positivity ) ; simp_all +decide [ Filter.eventually_inf_principal ] ;) (fun m hm => by
      exact hnd K ( by linarith [ show ( K₀' : ℤ ) ≤ K by linarith [ show ( ∑ i ∈ Finset.range ( J + 1 ), ( 2 * M i + s i ) : ℤ ) ≥ 0 by exact_mod_cast Nat.zero_le _ ] ] ) m hm) m hm;
    refine' ⟨ C, hC.1, _ ⟩;
    simp_all +decide [ Filter.eventually_inf_principal ];
    refine' ⟨ hC.2.choose, fun n hn hn' => le_trans ( hC.2.choose_spec n hn hn' ) _ ⟩;
    by_cases hn : n = 0 <;> simp_all +decide [ div_eq_mul_inv ];
    exact mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( mod_cast Nat.one_le_iff_ne_zero.mpr hn ) ( by linarith [ Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i + s i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, hm ⟩ ) ] ) ) ) hC.1

/-
**Combined branch stability** (the heart of O5 + O7).  For every `K ≥ K₀` and depth
`m ≤ J`, eventually on the level-`J` class the floor of the real Gauss iterate equals the
branch floor value, and its fractional part is pinched into `(0,1)`.
-/
theorem branch_stab_all (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧ ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        (⌊realGaussIter m (pval L (K : ℤ) n)⌋ : ℝ)
            = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) ∧
          c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L (K : ℤ) n)) ∧
            Int.fract (realGaussIter m (pval L (K : ℤ) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
  revert J;
  intro J
  obtain ⟨M, c, K₀, hc, h_nondeg, h_floor_int, h_track⟩ := branch_track_class β hL J;
  refine' ⟨ M, c / 2, K₀, half_pos hc, _ ⟩;
  intro K hK m hm
  obtain ⟨C, hC₀, hC⟩ := h_track K hK m hm
  set l := atTop ⊓ 𝓟 {n | n ≡ β.b J [MOD β.Ds J]} with hl_def
  have hl : l ≤ atTop := by
    exact inf_le_left;
  obtain ⟨hdist, hfe, hfloor, hbfl⟩ : (∀ᶠ n : ℕ in l, c / (n : ℝ) ^ M m ≤ Int.fract (pval (β.tower m) (K : ℤ) n) ∧ Int.fract (pval (β.tower m) (K : ℤ) n) ≤ 1 - c / (n : ℝ) ^ M m) ∧ (∀ᶠ n : ℕ in l, Int.fract (pval (β.tower m) (K : ℤ) n) = pval (β.bfr m) (K : ℤ) n) ∧ (∀ᶠ n : ℕ in l, ⌊realGaussIter m (pval L (K : ℤ) n)⌋ = ⌊pval (β.tower m) (K : ℤ) n⌋) ∧ (∀ᶠ n : ℕ in l, pval (β.bfl m) (K : ℤ) n = (bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℝ)) := by
    refine' ⟨ _, _, _, _ ⟩;
    · apply branch_dist_int β l hl m (K : ℤ) c hc (M m) (by
      exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm )) (by
      exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm ));
    · apply branch_int_fract;
      exact hl;
      exact hc;
      exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm );
      exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm );
    · apply floor_stability_on l hl (fun n => realGaussIter m (pval L (K : ℤ) n)) (fun n => pval (β.tower m) (K : ℤ) n) (M m + 1) (M m) c C hc (Nat.lt_succ_self _);
      · exact Filter.eventually_inf_principal.mpr hC;
      · apply branch_dist_int β l hl m (K : ℤ) c hc (M m) (by
        exact Filter.eventually_inf_principal.mpr ( h_floor_int K hK m hm )) (by
        exact Filter.eventually_inf_principal.mpr ( h_nondeg K hK m hm ));
    · have := pval_bfl_eq_bfloorVal β m ( K : ℤ ) ( by positivity );
      exact Filter.eventually_inf_principal.mpr ( this.mono fun n hn hn' => hn );
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n ≡ β.b J [MOD β.Ds J] → C / (n : ℝ) ^ (M m + 1) ≤ (c / 2) / (n : ℝ) ^ M m := by
    use Nat.ceil (2 * C / c) + 1;
    intro n hn hn'; rw [ div_le_div_iff₀ ];
    · have := Nat.lt_of_ceil_lt hn;
      rw [ div_lt_iff₀ ] at this <;> first | positivity | ring_nf at * ; nlinarith [ pow_nonneg ( Nat.cast_nonneg n : ( 0 : ℝ ) ≤ n ) ( M m ) ] ;
    · exact_mod_cast pow_pos ( by linarith ) _;
    · exact_mod_cast pow_pos ( by linarith ) _;
  rw [ Filter.eventually_inf_principal ] at *;
  filter_upwards [ hdist, hfe, hfloor, hbfl, hC, Filter.eventually_ge_atTop N ] with n hn hn' hn'' hn''' hn'''' hn''''';
  intro hn''''''; specialize hn hn''''''; specialize hn' hn''''''; specialize hn'' hn''''''; specialize hn''' hn''''''; specialize hn'''' hn''''''; specialize hn''''' ; simp_all +decide [ abs_le ] ;
  rw [ Int.fract, hn'' ];
  rw [ Int.fract ] at hn';
  rw [ show pval ( β.tower m ) ( K : ℤ ) n = pval ( β.bfl m ) ( K : ℤ ) n + pval ( β.bfr m ) ( K : ℤ ) n from pval_tower_split β m ( K : ℤ ) n ] at *;
  grind

/-! ## §C.  The keystone: per-residue ordered stability (Theorem 3.6′) -/

/-- **O5 (branch non-degeneracy, real side; discharges `hnondeg`).**
Along the class, the fractional parts of the real Gauss iterates of the truncated
governing value are pinched away from `0` and `1` by a fixed negative power of `n`.
Proof route: at each depth `m ≤ J`, `realGaussIter m (pval L K n)` tracks
`bfloorVal + (value of bfract)`; `bfract` has positive leading coefficient (O4) and
finite order `s_m`, so its value on the class is `≍ n^{-s_m}` and `< 1 - c·n^{-M}`
(via `pval_pos_of_leadingCoeff_pos`-style bounds); pick `M m := s_m` and `K₀` from the
usual budget.  This is the branch analog of `NonDegeneracy.lean`, whose single-series
version is already proved for the ordered floor. -/
theorem branch_nondeg (hL : ¬ IsRat L) (J : ℕ) :
    ∃ (M : ℕ → ℕ) (c : ℝ) (K₀ : ℕ), 0 < c ∧
      ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L (K : ℤ) n)) ∧
          Int.fract (realGaussIter m (pval L (K : ℤ) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
  obtain ⟨M, c, K₀, hc, H⟩ := branch_stab_all β hL J
  exact ⟨M, c, K₀, hc, fun K hK m hm => (H K hK m hm).mono (fun n h hcl => (h hcl).2)⟩

/-
**O6 (class-restricted bridge).**  `formal_stability_i_governs`, relativized to a
residue class: same statement, with `Governs` weakened to `GovernsOn`, `hnondeg`
restricted to the class, and the conclusion holding eventually **on the class**.
Proof route: the existing proof relativizes verbatim — every `∀ᶠ n in atTop` becomes
`∀ᶠ n in atTop, n ∈ S → …` (i.e. `BigOpowOn`), and `Governs.toOn` supplies the
hypothesis.  No new analysis.
-/
theorem formal_stability_i_governs_on (S : Set ℕ)
    (a : ℕ → ℝ) (hgov : GovernsOn S L a)
    (D : ℕ) (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧
        Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ᶠ n in atTop, n ∈ S → |a n - pval L ((Nsched 0 : ℤ) - 1) n| ≤ C₀ / (n : ℝ) ^ Nsched 0 := by
    convert hgov ( ( Nsched 0 : ℤ ) - 1 ) using 1;
    unfold BigOpowOn; aesop;
  have hC₂ : ∀ᶠ n : ℕ in atTop, n ∈ S → |a n - pval L (↑(Nsched 0) - 1) n| ≤ max C₀ 0 / (n : ℝ) ^ Nsched 0 := by
    filter_upwards [ hC₀ ] with n hn hn' using le_trans ( hn hn' ) ( by gcongr ; norm_num );
  have := formal_stability_i_on ( l := atTop ⊓ 𝓟 S ) ( inf_le_left ) a ( fun n => pval L ( ↑ ( Nsched 0 ) - 1 ) n ) D M Nsched c ( max C₀ 0 ) hc ( le_max_right _ _ ) hbud hsched ?_ ?_ <;> simp_all +decide [ Filter.eventually_inf_principal ]

/-- **O7 (the tracking identity — the genuinely new content).**  Along the class, the
floor of the `m`-th *real* Gauss iterate of the truncated governing value equals the
branch formal floor value, for every `m ≤ J` and all sufficiently large truncation `K`.

Proof route (induction on `m`, entirely finite-dimensional):
* base: `pval L K n = bfloorVal(L) + pval (bfract L) K' n + O(n^{-K})` on the class,
  by `pvalQ_cast`, O3 (the floor value is the integer), and O4/O5 (the fractional value
  lies in `(0,1)` at polynomial distance from the endpoints); `floor_stability`
  (Lemma 3.3, proved in `Stability.lean`) then pins the floor;
* step: one real Gauss iteration = drop the floor and invert; `inversion_stability`
  (Lemma 3.4, proved) transports the `O(n^{-·})` error; the branch tower performs the
  same two operations formally (`bfract`, `bgauss`), so the identity propagates with
  the standard budget bookkeeping (as in `bridge_step`, proved in
  `FormalStabilityI.lean`). -/
theorem branch_tracking (hL : ¬ IsRat L) (J : ℕ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ m ≤ J,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
        (⌊realGaussIter m (pval L (K : ℤ) n)⌋ : ℝ)
          = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨M, c, K₀, hc, H⟩ := branch_stab_all β hL J
  exact ⟨K₀, fun K hK m hm => (H K hK m hm).mono (fun n h hcl => (h hcl).1)⟩

/-
**O8 = Theorem 3.6′ (per-residue ordered stability; the keystone).**
For `a` governed by an irrational `L` and any branch datum, the real partial quotients
along the class eventually equal the branch formal floor values, at every depth.

Assembly: `Governs.toOn` + O5 (nondegeneracy) feed O6 (class bridge), whose conclusion
composes with O7 (tracking).  Note the class used is the *finest* one (level `J`),
which lies inside the level-`m` class for `m ≤ J` by `hcoh`/`hdvd`.
-/
theorem per_residue_stability (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (hgov : Governs L a) (J : ℕ) :
    ∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n ≡ β.b J [MOD β.Ds J] →
      realPQ m (a n) = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨M, c, K₀, hc, hnd⟩ := branch_nondeg β hL J
  obtain ⟨K₇, htrack⟩ := branch_tracking β hL J
  let Kbound := max K₀ K₇
  let Nsched : ℕ → ℕ := fun m => (∑ i ∈ Finset.Icc m J, 2 * M i) + Kbound + 1
  have hNsched0 : Nsched 0 - 1 = (Nsched 0 : ℤ) - 1 := by
    rfl
  have hbud : ∀ m ≤ J, 2 * M m < Nsched m := by
    exact fun m hm => lt_add_of_le_of_pos ( le_add_of_le_of_nonneg ( Finset.single_le_sum ( fun i _ => Nat.zero_le ( 2 * M i ) ) ( Finset.mem_Icc.mpr ⟨ le_rfl, hm ⟩ ) ) ( Nat.zero_le _ ) ) zero_lt_one;
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m := by
    intro m hm; simp +arith +decide [ Nsched ] ; ring;
    rw [ show Finset.Icc m J = Finset.Icc ( m + 1 ) J ∪ { m } by ext x; simp +decide ; omega, Finset.sum_union ] <;> norm_num ; ring ; norm_num
  generalize_proofs at *; (
  intro m hm
  have hnd' : ∀ᶠ n in atTop, n ≡ β.b J [MOD β.Ds J] → c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m := by
    convert hnd ( Nsched 0 - 1 ) _ m hm using 1
    generalize_proofs at *; (
    lia);
    grind
  generalize_proofs at *; (
  have := @formal_stability_i_governs_on;
  specialize this { n | n ≡ β.b J [MOD β.Ds J] } a (Governs.toOn { n | n ≡ β.b J [MOD β.Ds J] } hgov) J M Nsched c hc hbud hsched (fun m hm => by
    convert hnd ( Nsched 0 - 1 ) ( Nat.le_sub_one_of_lt ( by
      exact lt_of_le_of_lt ( le_max_left _ _ ) ( Nat.lt_succ_of_le ( Nat.le_add_left _ _ ) ) ) ) m hm using 1
    generalize_proofs at *; (
    rw [ Nat.cast_sub ] <;> norm_num ; linarith [ show 0 < Nsched 0 from Nat.succ_pos _ ] ;)) m hm
  generalize_proofs at *; (
  filter_upwards [ this, htrack ( Nsched 0 - 1 ) ( by
    exact Nat.le_sub_one_of_lt ( lt_add_of_le_of_pos ( le_add_of_nonneg_of_le ( Nat.zero_le _ ) ( le_max_right _ _ ) ) zero_lt_one ) ) m hm ] with n hn hn' using by aesop;)))

/-! ## §D.  Per-branch degree growth (Lemma 5.2′) and divergence -/

/-
**O9 (divergence at pole depths, along the class).**  At a pole depth `m`, the
branch floor value tends to `+∞` along the class.  Proof route: `PoleDepth` means the
tower has a genuine pole part; positivity of the leading coefficient (for `m ≥ 1`, the
tower is an inverse of a positive-leading series, O4) makes the dominant term of
`bfloorVal` a positive-leading polynomial of positive degree on the class;
`pval_pos_of_leadingCoeff_pos` (proved, `OrderedFloor.lean`) supplies the lower bound.
-/
theorem bfloorVal_tendsto_atTop (hL : ¬ IsRat L) {m : ℕ} (hm : 1 ≤ m)
    (hpole : β.PoleDepth m) :
    Tendsto (fun k : ℕ => (bfloorVal (β.tower m) (β.Ds m) (β.b m)
        (β.b m % β.Ds m + k * β.Ds m) : ℝ)) atTop atTop := by
  -- From hpole (β.PoleDepth m), we know (β.tower m).order < 0. Since m ≥ 1, m = m' + 1 for m' ≥ 0.
  have h_order_neg : (β.tower m).order < 0 := by
    exact hpole;
  -- By `pval_tendsto_atTop`, we know that `Tendsto (fun n => pval (β.tower m) 0 n) atTop atTop`.
  have h_pval_tendsto : Filter.Tendsto (fun n => pval (β.tower m) 0 n) Filter.atTop Filter.atTop := by
    apply QPCF.pval_tendsto_atTop;
    · exact fun h => by simp +decide [ h ] at h_order_neg;
    · assumption;
    · exact le_of_lt h_order_neg;
    · -- By definition of `tower`, we know that `tower m = bgauss (tower (m - 1)) (Ds (m - 1)) (b (m - 1))`.
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by linarith);
      have h_leading_coeff_pos : 0 < (bfract (β.tower m') (β.Ds m') (β.b m')).leadingCoeff := by
        exact bfract_leadingCoeff_pos ( tower_not_isRat β hL m' ) _ _;
      have h_leading_coeff_pos : (bfract (β.tower m') (β.Ds m') (β.b m'))⁻¹ * (bfract (β.tower m') (β.Ds m') (β.b m')) = 1 := by
        exact inv_mul_cancel₀ ( by aesop );
      have h_leading_coeff_pos : (bfract (β.tower m') (β.Ds m') (β.b m'))⁻¹.leadingCoeff * (bfract (β.tower m') (β.Ds m') (β.b m')).leadingCoeff = 1 := by
        rw [ ← HahnSeries.leadingCoeff_mul, h_leading_coeff_pos, HahnSeries.leadingCoeff_one ];
      exact lt_of_not_ge fun h => by nlinarith!;
  -- By `pvalQ_cast`, we know that `((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ):ℝ) = pval (β.tower m) 0 n - (bconst (β.tower m) (β.Ds m) (β.b m) + (if bcorr (β.tower m) (β.Ds m) (β.b m) then 1 else 0))`.
  have h_cast : ∀ n : ℕ, ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ):ℝ) = pval (β.tower m) 0 n - (bconst (β.tower m) (β.Ds m) (β.b m) + (if bcorr (β.tower m) (β.Ds m) (β.b m) then 1 else 0)) := by
    intro n; rw [ bfloorVal ] ;
    split_ifs <;> norm_num [ pvalQ_cast ] ; ring;
  simp_all +decide [ Filter.tendsto_atTop_atTop ];
  exact fun x => by obtain ⟨ i, hi ⟩ := h_pval_tendsto ( x + ( bconst ( β.tower m ) ( β.Ds m ) ( β.b m ) + if bcorr ( β.tower m ) ( β.Ds m ) ( β.b m ) then 1 else 0 ) ) ; exact ⟨ i, fun n hin => by linarith [ hi ( β.b m % β.Ds m + n * β.Ds m ) ( by nlinarith [ Nat.zero_le ( β.b m % β.Ds m ), β.hDpos m ] ) ] ⟩ ;

/-
**O10 = Lemma 5.2′ (per-branch degree growth).**  Every branch tower of an
irrational series has infinitely many pole depths.

Proof route — this generalizes `Lemma51.lean` + `OrderedDegreeGrowth.lean`, and the
existing `ogaussG_order_infinitely_neg` is the trivial-branch special case: in an
all-`order ≥ 0` run, each tower step subtracts a rational constant in `[0,1)` (+0/1)
and inverts, i.e. runs a shifted rational continued-fraction step; rational-constant
exhaustion (`lemma_5_1`-style: the constants encountered form the CF of a rational and
terminate in `ℓ(c)` steps) forces a pole, since irrationality (`tower_not_isRat`)
rules out termination.  The `ocorr_forces_pole` phase analysis transfers with `ocorr`
replaced by the branch predicate `bcorr`.
-/
theorem btower_order_infinitely_neg (hL : ¬ IsRat L) :
    {m : ℕ | β.PoleDepth m}.Infinite := by
  by_contra h;
  obtain ⟨ N, hN ⟩ : ∃ N, ∀ m ≥ N, 0 ≤ (β.tower m).order := by
    exact Set.finite_iff_bddAbove.mp ( Classical.not_not.mp h ) |> fun ⟨ N, hN ⟩ => ⟨ N + 1, fun m hm => not_lt.mp fun contra => not_lt_of_ge ( hN contra ) hm ⟩;
  -- By induction on $k$, we show that $\beta.tower (N + k) = \text{ogaussG}^k (\beta.tower N)$.
  have h_ind : ∀ k, β.tower (N + k) = (ogaussG^[k] (β.tower N)) := by
    intro k;
    induction' k with k ih;
    · rfl;
    · rw [ Nat.add_succ, Function.iterate_succ_apply', ← ih ];
      exact bgauss_eq_ogaussG_of_order_nonneg ( hN _ ( Nat.le_add_right _ _ ) ) _ _;
  obtain ⟨ k, hk ⟩ := ogaussG_order_infinitely_neg ( β.tower_not_isRat hL N ) 0;
  grind

end BranchDatum

/-! ## §E.  The limit-point construction and unconditional Theorem 7.1 -/

/-- **O11 (adapted branch through an infinite set).**  Every infinite `S ⊆ ℕ` admits a
branch datum each of whose classes meets `S` in an infinite set.  Proof route:
dependent choice interleaving (i) `isFloorPeriod_exists` + `Nat.lcm` to refine the
schedule one depth at a time (using `IsFloorPeriod.of_dvd`), and (ii) infinite
pigeonhole on the finitely many residues mod `Ds (m+1)` inside the previous class.
This is the elementary form of "an infinite set clusters at a point of `Ẑ`". -/

/-
**Infinite pigeonhole on residues.**  An infinite set has an infinite residue class
for any positive modulus.
-/
theorem exists_infinite_class (T : Set ℕ) (hT : T.Infinite) (D : ℕ) (hD : 0 < D) :
    ∃ r : ℕ, {n ∈ T | n ≡ r [MOD D]}.Infinite := by
  by_contra! h_contra; simp_all +decide [ Nat.ModEq ] ;
  exact hT <| Set.Finite.subset ( Set.Finite.biUnion ( Set.finite_lt_nat D ) fun r hr => h_contra r ) fun x hx => by simp +decide ; have := Nat.mod_lt x hD; aesop;

/-
**The refinement step of O11.**  Given an infinite class `T = {n ∈ S | n ≡ b [MOD D]}`
and a series `F` (the next tower value), there is a refined modulus `D'` (a multiple of `D`
and a floor period of `F`) and residue `b'` (coherent with `b` mod `D`) whose class is still
infinite.
-/
theorem refine_step (F : ℚ⸨X⸩) (T : Set ℕ) (hT : T.Infinite) (D b : ℕ) (hD : 0 < D)
    (hTb : ∀ n ∈ T, n ≡ b [MOD D]) :
    ∃ D' b' : ℕ, 0 < D' ∧ D ∣ D' ∧ IsFloorPeriod F D' ∧ b' ≡ b [MOD D] ∧
      {n ∈ T | n ≡ b' [MOD D']}.Infinite ∧ (∀ n ∈ {n ∈ T | n ≡ b' [MOD D']}, n ≡ b' [MOD D']) := by
  obtain ⟨ P, hP ⟩ := isFloorPeriod_exists F;
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, {n ∈ T | n ≡ b' [MOD Nat.lcm D P]}.Infinite := by
    convert exists_infinite_class T hT ( Nat.lcm D P ) ( Nat.lcm_pos hD hP.1 ) using 1;
  refine' ⟨ Nat.lcm D P, b', _, _, _, _, hb', _ ⟩ <;> norm_num;
  · exact ⟨ hD, hP.1 ⟩;
  · exact Nat.dvd_lcm_left _ _;
  · exact IsFloorPeriod.of_dvd hP ( Nat.lcm_pos hD hP.1 ) ( Nat.dvd_lcm_right _ _ );
  · obtain ⟨ n, hn ⟩ := hb'.nonempty; have := hn.2.of_dvd ( Nat.dvd_lcm_left D P ) ; simp_all +decide [ Nat.ModEq ] ;

theorem exists_adapted_branch (L : ℚ⸨X⸩) (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m, {n ∈ S | n ≡ β.b m [MOD β.Ds m]}.Infinite := by
  by_contra! h_contra';
  -- Let's choose any $D$ and $b$ such that $D > 0$ and $b \equiv 0 \pmod{D}$.
  obtain ⟨D, b, hD_pos, hb_mod⟩ : ∃ D b : ℕ, 0 < D ∧ IsFloorPeriod L D ∧ {n ∈ S | n ≡ b [MOD D]}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ b [MOD D]}, n ≡ b [MOD D]) := by
    convert refine_step L S hS 1 0 ( by norm_num ) ( fun n _ => Nat.modEq_one .. ) using 1;
    simp +decide [ Nat.modEq_one ];
  have h_step : ∀ (D b : ℕ) (F : ℚ⸨X⸩), 0 < D → IsFloorPeriod F D → {n ∈ S | n ≡ b [MOD D]}.Infinite → ∃ (D' b' : ℕ), 0 < D' ∧ D ∣ D' ∧ IsFloorPeriod (bgauss F D b) D' ∧ b' ≡ b [MOD D] ∧ {n ∈ S | n ≡ b' [MOD D']}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ b' [MOD D']}, n ≡ b' [MOD D']) := by
    intros D b F hD_pos hF_period hS_inf
    obtain ⟨D', b', hD'_pos, hD'_div, hF'_period, hb'_mod, hS'_inf⟩ := refine_step (bgauss F D b) {n ∈ S | n ≡ b [MOD D]} (by
    exact hS_inf) D b hD_pos (by
    exact fun n hn => hn.2);
    use D', b';
    simp_all +decide [ Nat.ModEq ];
    exact hS'_inf.mono fun x hx => ⟨ hx.1.1, hx.2 ⟩;
  choose! D' b' hD' hb' using h_step;
  -- Define the sequences Ds and bfun recursively.
  have h_seq : ∃ (Ds : ℕ → ℕ) (bfun : ℕ → ℕ) (t : ℕ → ℚ⸨X⸩), Ds 0 = D ∧ bfun 0 = b ∧ t 0 = L ∧ ∀ m, Ds (m + 1) = D' (Ds m) (bfun m) (t m) ∧ bfun (m + 1) = b' (Ds m) (bfun m) (t m) ∧ t (m + 1) = bgauss (t m) (Ds m) (bfun m) := by
    use fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.1;
    use fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.2.1, fun m => Nat.iterate (fun p => (D' p.1 p.2.1 p.2.2, b' p.1 p.2.1 p.2.2, bgauss p.2.2 p.1 p.2.1)) m (D, b, L) |>.2.2;
    simp +decide [ Function.iterate_succ_apply' ];
  obtain ⟨ Ds, bfun, t, hDs, hbfun, ht, h ⟩ := h_seq;
  have h_seq : ∀ m, 0 < Ds m ∧ IsFloorPeriod (t m) (Ds m) ∧ {n ∈ S | n ≡ bfun m [MOD Ds m]}.Infinite ∧ (∀ n ∈ {n ∈ S | n ≡ bfun m [MOD Ds m]}, n ≡ bfun m [MOD Ds m]) := by
    intro m; induction m <;> simp_all +decide ;
  have h_seq : ∀ m, t m = btower L Ds bfun m := by
    intro m; induction' m with m ih <;> simp_all +decide [ btower ] ;
  rename_i h_seq';
  obtain ⟨ m, hm ⟩ := h_contra' ⟨ Ds, bfun, fun m => h_seq' m |>.1, fun m => h m |>.1.symm ▸ hb' _ _ _ ( h_seq' m |>.1 ) ( h_seq' m |>.2.1 ) ( h_seq' m |>.2.2.1 ) |>.1, fun m => h m |>.2.1.symm ▸ hb' _ _ _ ( h_seq' m |>.1 ) ( h_seq' m |>.2.1 ) ( h_seq' m |>.2.2.1 ) |>.2.2.1, fun m => h_seq m ▸ h_seq' m |>.2.1 ⟩;
  exact hm.not_infinite <| h_seq' m |>.2.2.1

/-- General-sequence form of Theorem 7.1: same conclusion for any `a` governed by an
irrational `L` (Theorem 7.1 as the paper states it, with the governing-series hypothesis
made explicit).  Same assembly as O12 with `(L, a)` in place of
`(oneAddPow α, ratPowSeq α)`. -/
theorem collective_unboundedness_of_governs (L : ℚ⸨X⸩) (hL : ¬ IsRat L)
    (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (a n)|}.Infinite := by
  obtain ⟨β, hβ⟩ := exists_adapted_branch L S hS;
  refine Set.Infinite.mono ?_ ( β.btower_order_infinitely_neg hL |> Set.Infinite.diff <| Set.finite_singleton 0 );
  intro J hJ M;
  -- From `bfloorVal_tendsto_atTop β hL (show 1 ≤ J) (‹PoleDepth J›)`: the map `k ↦ (bfloorVal (β.tower J) D b (b % D + k*D):ℝ)` tends to `atTop`, so `∃ K₀, ∀ k ≥ K₀, M < (bfloorVal (β.tower J) D b (b % D + k*D):ℝ)`.
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, M < (bfloorVal (β.tower J) (β.Ds J) (β.b J) (β.b J % β.Ds J + k * β.Ds J) : ℝ) := by
    have := β.bfloorVal_tendsto_atTop hL ( Nat.pos_of_ne_zero hJ.2 ) hJ.1;
    exact Filter.eventually_atTop.mp ( this.eventually_gt_atTop M );
  -- From `per_residue_stability β hL a hgov J J (le_refl J)`: `∀ᶠ n in atTop, n ≡ b [MOD D] → realPQ J (a n) = (bfloorVal (β.tower J) D b n : ℝ)`; get `N₀` such that this holds for all `n ≥ N₀`.
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≡ β.b J [MOD β.Ds J] → realPQ J (a n) = (bfloorVal (β.tower J) (β.Ds J) (β.b J) n : ℝ) := by
    have := β.per_residue_stability hL a hgov J J (le_refl J);
    exact Filter.eventually_atTop.mp this;
  -- Since `{n ∈ S | n ≡ b [MOD D]}` is infinite, we can find `n ∈ S` such that `n ≡ b [MOD D]` and `n ≥ max N₀ ((K₀+1)*D)`.
  obtain ⟨n, hnS, hnMOD, hnN₀⟩ : ∃ n ∈ S, n ≡ β.b J [MOD β.Ds J] ∧ n ≥ max N₀ ((K₀ + 1) * β.Ds J) := by
    exact Exists.elim ( hβ J |> Set.Infinite.exists_gt <| Max.max N₀ ( ( K₀ + 1 ) * β.Ds J ) ) fun n hn => ⟨ n, hn.1.1, hn.1.2, hn.2.le ⟩;
  -- Since `n ≡ b [MOD D]` means `n % D = b % D`, we have `n = b % D + (n / D) * D` (from `Nat.div_add_mod`: `D*(n/D) + n%D = n`; rearrange with `n%D = b%D`). Also `n ≥ (K₀+1)*D` gives `n / D ≥ K₀`.
  have hn_eq : n = β.b J % β.Ds J + (n / β.Ds J) * β.Ds J := by
    rw [ ← hnMOD, Nat.mod_add_div' ]
  have hn_div : n / β.Ds J ≥ K₀ := by
    nlinarith [ Nat.div_add_mod n ( β.Ds J ), Nat.mod_lt n ( β.hDpos J ), le_max_right N₀ ( ( K₀ + 1 ) * β.Ds J ) ];
  grind +splitIndPred

/-- **O12 = Theorem 7.1, unconditional (the final target).**
For every non-integer rational `α` and every infinite `S ⊆ ℕ`, there are infinitely
many depths `J` at which `{PQ_J(((n+1)/n)^α) : n ∈ S}` is unbounded.  This is
`collective_unboundedness_of_governs` applied to `L = oneAddPow α`, `a = ratPowSeq α`
(irrationality and governance supplied by `ratPow_irrational_and_governed'`). -/
theorem collective_unboundedness_ratPow_unconditional (α : ℚ) (hα : α.den ≠ 1)
    (S : Set ℕ) (hS : S.Infinite) :
    {J : ℕ | ∀ M : ℝ, ∃ n ∈ S, M < |realPQ J (ratPowSeq α n)|}.Infinite :=
  collective_unboundedness_of_governs (oneAddPow α) (ratPow_irrational_and_governed' α hα).1
    (ratPowSeq α) (ratPow_irrational_and_governed' α hα).2 S hS

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.PQStructure
   ###################################################################### -/
section
/-!
# Partial-quotient structure of governed sequences (forward direction)

This file records the *honest, provable* connection between the machine-checked main
isomorphism (stated over the governance ring, Definition 3.1) and the paper's
description of the sequence space in terms of **continued fractions with asymptotically
quasi-polynomial partial quotients** (Definition 3.2, case (A)).

The result proved here is the **forward** direction:

> If `a` is governed by an *irrational* Laurent series `L` (this covers every flagship
> example of the paper — `R_N`, `cos(1/n)`, `((n+1)/n)^α`), then there is an adapted
> residue schedule `β` such that at every continued-fraction depth `m`, on its residue
> class, the integer partial quotient `⌊realPQ m (a n)⌋` eventually **equals a genuine
> quasi-polynomial** in `n` (`realPQ_floor_quasiPoly_on_class`).

That is precisely Definition 3.2 case (A).  It is a direct consequence of the verified
per-residue stability theorem (`per_residue_stability`, Theorem 3.6′) together with the
observation that the branch floor value `bfloorVal` is itself a quasi-polynomial
(`bfloorVal_isQuasiPoly`, a specialization of Lemma 2.2 `floor_isQuasiPoly`).

The *converse* direction (Definition 3.2 ⟹ governance, the corrected Proposition 3.7)
requires new continued-fraction convergent theory not in Mathlib and is not established
here; see `REMAINS_TO_VERIFY.md`.

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-
**Lemma 2.2, branch form.**  The branch floor value `n ↦ ⌊bfloorVal F D r n⌋` is a
quasi-polynomial.  Indeed `bfloorVal F D r n = pvalQ F 0 n - c` where `c` is a constant
depending only on `(F, D, r)`, and `pvalQ F 0 n = P.eval n` for a fixed `P ∈ ℚ[x]`
(`exists_poly_pvalQ_zero`); hence `⌊bfloorVal F D r n⌋ = ⌊(P - C c).eval n⌋`, which is a
quasi-polynomial by `floor_isQuasiPoly`.
-/
theorem bfloorVal_isQuasiPoly (F : ℚ⸨X⸩) (D r : ℕ) :
    IsQuasiPoly (fun n => ⌊(bfloorVal F D r n : ℚ)⌋) := by
  obtain ⟨ P, hP ⟩ := QPCF.exists_poly_pvalQ_zero F;
  obtain ⟨ D, hD, g, hg ⟩ := QPCF.floor_isQuasiPoly ( P - Polynomial.C ( bconst F D r + if bcorr F D r then 1 else 0 ) );
  use D, hD, g;
  simp_all +decide [ bfloorVal ];
  convert hg using 3 ; split_ifs <;> simp +decide [ sub_sub ]

/-- **A1 (per-residue stability, packaged).**  If `a` is governed by an irrational `L`,
then along an adapted residue schedule its depth-`m` real partial quotient eventually
equals the branch formal-floor value `bfloorVal (β.tower m) …` on the class.  This is a
direct repackaging of `per_residue_stability` with the branch supplied by
`exists_adapted_branch`. -/
theorem realPQ_eq_bfloorVal_on_class
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m : ℕ,
      ∀ᶠ n : ℕ in atTop, n ≡ β.b m [MOD β.Ds m] →
        realPQ m (a n) = ((bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ) : ℝ) := by
  obtain ⟨β, -⟩ := exists_adapted_branch L S hS
  exact ⟨β, fun m => (β.per_residue_stability hL a hgov m) m le_rfl⟩

/-- **Forward direction of the partial-quotient characterization (Definition 3.2, case
(A)).**  A sequence governed by an irrational Laurent series is a continued fraction
whose integer partial quotients are, on each residue class of an adapted modulus schedule,
eventually equal to a genuine quasi-polynomial in `n`.

This is the honest, machine-checked forward half of the paper's identification of the
sequence space with the governance ring.  It applies to every flagship example of the
paper (each is governed by a single irrational series). -/
theorem realPQ_floor_quasiPoly_on_class
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ β : BranchDatum L, ∀ m : ℕ,
      ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
        ∀ᶠ n : ℕ in atTop, n ≡ β.b m [MOD β.Ds m] → ⌊realPQ m (a n)⌋ = g n := by
  obtain ⟨β, hβ⟩ := realPQ_eq_bfloorVal_on_class hL a hgov S hS
  refine ⟨β, fun m => ⟨fun n => ⌊(bfloorVal (β.tower m) (β.Ds m) (β.b m) n : ℚ)⌋,
    bfloorVal_isQuasiPoly _ _ _, ?_⟩⟩
  filter_upwards [hβ m] with n hn hclass
  rw [hn hclass]
  exact_mod_cast rfl

/-! ############################################################################
    ##  Strengthening: the forward image lands in the *corrected* Definition 3.2
    ##  space — genuine per-class polynomials, integrality, and the √2-excluding
    ##  degree-growth clause (C).  Strictly forward (governance ⟹ PQ structure);
    ##  independent of the converse bridge obligations P4/P5.
    ############################################################################ -/

/-- Canonical polynomial whose evaluation at `n` reproduces the polynomial-part
Poincaré value `pvalQ F 0 n`.  This is the explicit witness of
`exists_poly_pvalQ_zero`, made into a named definition so its degree is accessible. -/
noncomputable def pvalPoly (F : ℚ⸨X⸩) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc F.order 0, Polynomial.C (F.coeff k) * Polynomial.X ^ (-k).toNat

theorem pvalQ_eq_pvalPoly_eval (F : ℚ⸨X⸩) (n : ℕ) :
    pvalQ F 0 n = (pvalPoly F).eval (n : ℚ) := by
  unfold QPCF.pvalQ QPCF.pvalPoly;
  rw [ Polynomial.eval_finset_sum, finsum_eq_sum_of_support_subset ];
  congr! 1;
  · cases ‹ℤ› <;> aesop;
  · intro k hk; by_cases hk' : k ≤ 0 <;> simp_all +decide [ Function.support ] ;
    exact le_of_not_gt fun h => hk.1 <| F.coeff_eq_zero_of_lt_order h

/-- The per-class branch floor **polynomial**: the genuine `ℚ[X]` whose evaluation at
`n` equals the branch floor value `bfloorVal F D r n` (Definition 3.2, case (A)).  It is
`pvalPoly F` shifted by the branch's rational floor constant. -/
noncomputable def bfloorPoly (F : ℚ⸨X⸩) (D r : ℕ) : Polynomial ℚ :=
  pvalPoly F - Polynomial.C (bconst F D r + if bcorr F D r then 1 else 0)

theorem bfloorVal_eq_bfloorPoly_eval (F : ℚ⸨X⸩) (D r n : ℕ) :
    (bfloorVal F D r n : ℚ) = (bfloorPoly F D r).eval (n : ℚ) := by
  unfold bfloorVal bfloorPoly; simp +decide [ pvalQ_eq_pvalPoly_eval ] ; ring;
  split_ifs <;> simp +decide [ * ]

/-
At every position `d ≥ 1` the branch-floor and `pvalPoly` coefficients agree
(the branch shift only moves the constant term).
-/
theorem bfloorPoly_coeff_of_pos (F : ℚ⸨X⸩) (D r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (bfloorPoly F D r).coeff d = (pvalPoly F).coeff d := by
  unfold bfloorPoly; aesop

/-
The coefficient of `pvalPoly F` at the top pole degree `(-F.order)` is the
non-vanishing leading coefficient `F.coeff F.order`.
-/
theorem pvalPoly_coeff_neg_order (F : ℚ⸨X⸩) (hord : F.order ≤ 0) :
    (pvalPoly F).coeff (-F.order).toNat = F.coeff F.order := by
  by_cases h : F.coeff F.order = 0 <;> simp_all +decide [ pvalPoly ];
  rw [ Finset.sum_eq_single ( HahnSeries.order F ) ] <;> norm_num;
  · grind;
  · grind +qlia

/-
**Degree lower bound at a pole depth.**  If `F` has a genuine pole
(`F.order < 0`, so `F ≠ 0`), its branch floor polynomial is non-constant.
-/
theorem bfloorPoly_natDegree_pos (F : ℚ⸨X⸩) (D r : ℕ) (hF : F ≠ 0)
    (hord : F.order < 0) :
    1 ≤ (bfloorPoly F D r).natDegree := by
  by_contra h_contra;
  have h_coeff : (bfloorPoly F D r).coeff (-F.order).toNat ≠ 0 := by
    rw [ bfloorPoly_coeff_of_pos F D r ( by omega ) ];
    rw [ pvalPoly_coeff_neg_order F ( le_of_lt hord ) ] ; exact HahnSeries.coeff_order_ne_zero hF;
  exact h_coeff ( Polynomial.coeff_eq_zero_of_natDegree_lt <| by linarith [ show ( -F.order ).toNat ≥ 1 from by omega ] )

/-
**Condition (C) — the √2-excluding degree-growth clause, forward direction.**
Along any branch datum of an irrational `L`, the branch floor polynomials have
unboundedly growing total degree: for every `B` there is a depth `M` with
`B ≤ ∑_{j ≤ M} natDegree (p j)`.  This is a direct consequence of
`btower_order_infinitely_neg` (infinitely many pole depths), each contributing at
least `1` to the degree sum via `bfloorPoly_natDegree_pos`.
-/
theorem branch_degree_growth (hL : ¬ IsRat L) (β : BranchDatum L) (B : ℕ) :
    ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M + 1),
      (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).natDegree := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T.card = B ∧ ∀ m ∈ T, (β.tower m).order < 0 := by
    have := β.btower_order_infinitely_neg hL;
    have := this.exists_subset_card_eq B; tauto;
  use T.sup id;
  refine' le_trans _ ( Finset.sum_le_sum_of_subset ( show T ⊆ Finset.range ( T.sup id + 1 ) from fun x hx => Finset.mem_range_succ_iff.mpr ( Finset.le_sup ( f := id ) hx ) ) );
  refine' le_trans _ ( Finset.sum_le_sum fun x hx => show ( bfloorPoly ( β.tower x ) ( β.Ds x ) ( β.b x ) |> Polynomial.natDegree ) ≥ 1 from _ );
  · aesop;
  · apply bfloorPoly_natDegree_pos;
    · exact fun h => by simpa [ h ] using hT.2 x hx;
    · exact hT.2 x hx

/-- **Strengthened forward direction (corrected Definition 3.2, case (A) + (C)).**
A sequence governed by an irrational Laurent series `L` admits an adapted modulus
schedule `D` and residue thread `b` together with genuine per-depth partial-quotient
polynomials `p m ∈ ℚ[X]` such that:

* (case A) on its residue class the depth-`m` real partial quotient *equals the
  polynomial* `p m` evaluated at `n` (not merely a floor of a quasi-polynomial);
* (integrality) `p m` takes integer values on the class (Definition 3.2);
* (condition C) the partial-quotient degrees sum to `∞` — the degree-growth clause
  that excludes the `√2` counterexample and makes the corrected Definition 3.2 space
  equal to the governance ring.

This is the honest, machine-checked forward half of the paper's identification,
strengthened to land in the *corrected* Definition 3.2 space.  It is strictly the
forward direction (governance ⟹ partial-quotient structure) and is independent of the
converse bridge obligations. -/
theorem realPQ_corrected_def_3_2_forward
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) :
    ∃ (D b : ℕ → ℕ) (p : ℕ → Polynomial ℚ),
      (∀ m, 0 < D m) ∧
      (∀ m, D m ∣ D (m + 1)) ∧
      (∀ m, ∀ᶠ n : ℕ in atTop,
          n ≡ b m [MOD D m] → realPQ m (a n) = (((p m).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ m, ∀ n : ℕ, 1 ≤ n → n ≡ b m [MOD D m] →
          ∃ z : ℤ, (p m).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ B : ℕ, ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M + 1), (p j).natDegree) := by
  obtain ⟨β, -⟩ := exists_adapted_branch L (Set.univ) Set.infinite_univ
  refine ⟨β.Ds, β.b, fun m => bfloorPoly (β.tower m) (β.Ds m) (β.b m),
    β.hDpos, β.hdvd, ?_, ?_, ?_⟩
  · intro m
    filter_upwards [(β.per_residue_stability hL a hgov m) m le_rfl] with n hn hclass
    rw [hn hclass, bfloorVal_eq_bfloorPoly_eval]
  · intro m n hn hclass
    obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper m) (β.b m) hn hclass
    exact ⟨z, by rw [← bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · exact fun B => branch_degree_growth hL β B

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.PQStructureAllResidues
   ###################################################################### -/
section
/-!
# All-residues, single-modulus quasi-polynomiality of governed partial quotients

This file upgrades the *class-restricted* forward result of `PQStructure.lean`
(`realPQ_floor_quasiPoly_on_class`: agrees with a quasi-polynomial along **one** adapted
residue class) to the **all-residues, single-modulus** statement:

> For `a` governed by a single **irrational** `L` (this covers every flagship example of
> the paper — `R_N`, `cos(1/n)`, `((n+1)/n)^α`), the depth-`m` integer partial-quotient
> function `n ↦ ⌊realPQ m (a n)⌋` is **eventually equal to a genuine quasi-polynomial**
> (one modulus, all residues) at each fixed depth `m`.

That is `realPQ_floor_isQuasiPoly_of_governs`, which lands exactly in Definition 3.2,
case (A), *for all residues at once*.

## The construction (finite frontier at fixed depth `m`)

The crux is that at a **fixed** depth `m` the branch tree has a *finite frontier*: only
finitely many depth-`m` tower values occur, all captured by residues modulo a single
modulus.  We build this frontier explicitly with a **global refining modulus schedule**
`allResModulus` and the associated depth-`k` tower family `allResTower`:

* `allResModulus L 0 = chosenPeriod L`, a floor period of `L`;
* `allResModulus L (k+1)` is `allResModulus L k` times the product, over all residues
  `r` modulo `allResModulus L k`, of a floor period of the next tower value
  `bgauss (allResTower L k r) (allResModulus L k) r`.

Because `bgauss F D r` depends on `r` only through `r % D`, this single global schedule
is simultaneously a floor period of **every** depth-`k` tower value
(`allResTower_isFloorPeriod`), so each residue thread yields a genuine `BranchDatum`
(`allResBranch`).  Applying the verified `per_residue_stability` to the finitely many
residue threads modulo `allResModulus L m` and taking the (finite) maximum of the
per-class thresholds gives the all-residues statement.

This is the **forward** direction only (governance ⟹ partial-quotient structure); it is
independent of, and must not be conflated with, the converse bridge obligations
(P4/P5 in `MainTheoremBridge.lean`).

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-! ## A chosen floor period (any one works; non-canonical is fine here) -/

/-- A chosen floor period of `F` (via `isFloorPeriod_exists`). -/
noncomputable def chosenPeriod (F : ℚ⸨X⸩) : ℕ := (isFloorPeriod_exists F).choose

theorem chosenPeriod_spec (F : ℚ⸨X⸩) : IsFloorPeriod F (chosenPeriod F) :=
  (isFloorPeriod_exists F).choose_spec

theorem chosenPeriod_pos (F : ℚ⸨X⸩) : 0 < chosenPeriod F := (chosenPeriod_spec F).1

/-! ## The global refining modulus schedule and the depth-`k` tower family -/

/-- The frontier data at depth `k`: a modulus together with the depth-`k` tower value as
a function of the residue.  `allResTower L k r` depends on `r` only through `r %
allResModulus L k`. -/
noncomputable def allResData (L : ℚ⸨X⸩) : ℕ → ℕ × (ℕ → ℚ⸨X⸩)
  | 0 => (chosenPeriod L, fun _ => L)
  | (k+1) =>
      ((allResData L k).1 * ∏ r ∈ Finset.range (allResData L k).1,
          chosenPeriod (bgauss ((allResData L k).2 r) (allResData L k).1 r),
       fun r => bgauss ((allResData L k).2 (r % (allResData L k).1)) (allResData L k).1
          (r % (allResData L k).1))

/-- The global refining modulus schedule. -/
noncomputable def allResModulus (L : ℚ⸨X⸩) (k : ℕ) : ℕ := (allResData L k).1

/-- The depth-`k` tower value as a function of the residue. -/
noncomputable def allResTower (L : ℚ⸨X⸩) (k : ℕ) (r : ℕ) : ℚ⸨X⸩ := (allResData L k).2 r

@[simp] theorem allResModulus_zero : allResModulus L 0 = chosenPeriod L := rfl

@[simp] theorem allResTower_zero (r : ℕ) : allResTower L 0 r = L := rfl

theorem allResModulus_succ (k : ℕ) :
    allResModulus L (k + 1) = allResModulus L k *
      ∏ r ∈ Finset.range (allResModulus L k),
        chosenPeriod (bgauss (allResTower L k r) (allResModulus L k) r) := rfl

theorem allResTower_succ (k r : ℕ) :
    allResTower L (k + 1) r =
      bgauss (allResTower L k (r % allResModulus L k)) (allResModulus L k)
        (r % allResModulus L k) := rfl

/-- The global schedule is positive. -/
theorem allResModulus_pos (L : ℚ⸨X⸩) (k : ℕ) : 0 < allResModulus L k := by
  induction k with
  | zero => simpa using chosenPeriod_pos L
  | succ k ih =>
    rw [allResModulus_succ]
    exact Nat.mul_pos ih (Finset.prod_pos (fun r _ => chosenPeriod_pos _))

/-- The global schedule is refining. -/
theorem allResModulus_dvd_succ (L : ℚ⸨X⸩) (k : ℕ) :
    allResModulus L k ∣ allResModulus L (k + 1) := by
  rw [allResModulus_succ]; exact dvd_mul_right _ _

/-- **Key uniformity.**  The single global modulus `allResModulus L k` is a floor period
of **every** depth-`k` tower value simultaneously. -/
theorem allResTower_isFloorPeriod (L : ℚ⸨X⸩) (k r : ℕ) :
    IsFloorPeriod (allResTower L k r) (allResModulus L k) := by
  induction k with
  | zero => simpa using chosenPeriod_spec L
  | succ k ih =>
    rw [allResTower_succ]
    set s := r % allResModulus L k with hs
    have hslt : s < allResModulus L k := Nat.mod_lt _ (allResModulus_pos L k)
    have hdvd : chosenPeriod (bgauss (allResTower L k s) (allResModulus L k) s)
        ∣ allResModulus L (k + 1) := by
      rw [allResModulus_succ]
      exact (Finset.dvd_prod_of_mem
        (fun r => chosenPeriod (bgauss (allResTower L k r) (allResModulus L k) r))
        (Finset.mem_range.2 hslt)).mul_left (allResModulus L k)
    exact IsFloorPeriod.of_dvd (chosenPeriod_spec _) (allResModulus_pos L (k + 1)) hdvd

/-! ## Residue threads and the associated branch data -/

/-- The residue thread through a value `v`: its residues along the global schedule. -/
noncomputable def allResThread (L : ℚ⸨X⸩) (v : ℕ) (k : ℕ) : ℕ := v % allResModulus L k

theorem allResThread_coh (L : ℚ⸨X⸩) (v : ℕ) (k : ℕ) :
    allResThread L v (k + 1) ≡ allResThread L v k [MOD allResModulus L k] := by
  show (v % allResModulus L (k + 1)) % allResModulus L k
      = (v % allResModulus L k) % allResModulus L k
  rw [Nat.mod_mod_of_dvd v (allResModulus_dvd_succ L k), Nat.mod_mod]

/-- The branch tower along a residue thread matches the frontier tower family. -/
theorem btower_eq (L : ℚ⸨X⸩) (v k : ℕ) :
    btower L (allResModulus L) (allResThread L v) k
      = allResTower L k (v % allResModulus L k) := by
  induction k with
  | zero => simp [btower]
  | succ k ih =>
    rw [btower, ih, allResTower_succ]
    have h : (v % allResModulus L (k + 1)) % allResModulus L k = v % allResModulus L k :=
      Nat.mod_mod_of_dvd v (allResModulus_dvd_succ L k)
    rw [h]
    rfl

/-- The `BranchDatum` associated to the residue thread through `v`, built from the global
schedule. -/
noncomputable def allResBranch (L : ℚ⸨X⸩) (v : ℕ) : BranchDatum L where
  Ds := allResModulus L
  b := allResThread L v
  hDpos := allResModulus_pos L
  hdvd := allResModulus_dvd_succ L
  hcoh := allResThread_coh L v
  hper := fun k => by
    rw [btower_eq]; exact allResTower_isFloorPeriod L k _

@[simp] theorem allResBranch_Ds (L : ℚ⸨X⸩) (v : ℕ) :
    (allResBranch L v).Ds = allResModulus L := rfl

@[simp] theorem allResBranch_b (L : ℚ⸨X⸩) (v : ℕ) :
    (allResBranch L v).b = allResThread L v := rfl

theorem allResBranch_tower (L : ℚ⸨X⸩) (v m : ℕ) :
    (allResBranch L v).tower m = allResTower L m (v % allResModulus L m) :=
  btower_eq L v m

/-! ## A quasi-polynomial from a per-residue family of polynomials -/

/-
The floor of a per-residue family of rational polynomials is a quasi-polynomial.
-/
theorem floorFamily_isQuasiPoly {D : ℕ} (hD : 0 < D) (P : ZMod D → Polynomial ℚ) :
    IsQuasiPoly (fun n => ⌊(P (n : ZMod D)).eval (n : ℚ)⌋) := by
  -- By `fract_poly_periodic`, there exists a period `Er r` such that `Int.fract (P r).eval m = Int.fract (P r).eval n` whenever `m ≡ n [MOD Er r]`.
  obtain ⟨E, hE⟩ : ∃ E > 0, ∀ r : ZMod D, ∀ m n : ℕ, m ≡ n [MOD E] → Int.fract ((P r).eval (m : ℚ)) = Int.fract ((P r).eval (n : ℚ)) := by
    choose! E hE₁ hE₂ using fun r => QPCF.fract_poly_periodic ( P r );
    rcases D with ( _ | _ | D ) <;> simp_all +decide [ ZMod ];
    · exact ⟨ E 0, hE₁, hE₂ ⟩;
    · exact ⟨ ∏ r : Fin ( D + 1 + 1 ), E r, Finset.prod_pos fun _ _ => hE₁ _, fun r m n hmn => hE₂ r m n <| hmn.of_dvd <| Finset.dvd_prod_of_mem _ <| Finset.mem_univ _ ⟩;
  refine' ⟨ E * D, mul_pos hE.1 hD, fun z => ( P ( z.val : ZMod D ) ) - Polynomial.C ( Int.fract ( ( P ( z.val : ZMod D ) ).eval ( z.val : ℚ ) ) ), fun n => _ ⟩ ; simp +decide [ ZMod.val_natCast ];
  rw [ show ( n : ZMod D ) = ( n % ( E * D ) : ℕ ) from ?_ ];
  · have := hE.2 ( n % ( E * D ) ) n ( n % ( E * D ) ) ?_ <;> simp_all +decide [ Nat.ModEq ];
    rw [ ← this, Int.fract ] ; ring;
  · simp +decide [ ZMod.natCast_eq_natCast_iff' ]

/-! ## The all-residues upgrade -/

/-- **All-residues forward direction (Definition 3.2, case (A), single modulus).**
For `a` governed by an irrational Laurent series `L`, at each fixed continued-fraction
depth `m` the integer partial-quotient function `n ↦ ⌊realPQ m (a n)⌋` is eventually
equal to a genuine quasi-polynomial in `n` — one modulus covering **all** residues.

This strengthens `realPQ_floor_quasiPoly_on_class` (which covers only one adapted class)
to the full all-residues statement, via the finite depth-`m` frontier built above. It is
the honest, machine-checked forward half of the paper's identification of the sequence
space with the governance ring, delivered at all residues. -/
theorem realPQ_floor_isQuasiPoly_of_governs
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) (m : ℕ) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
      (∀ᶠ n : ℕ in atTop, ⌊realPQ m (a n)⌋ = g n) := by
  set D := allResModulus L m with hDdef
  have hDpos : 0 < D := allResModulus_pos L m
  haveI : NeZero D := ⟨hDpos.ne'⟩
  refine ⟨fun n =>
      ⌊(bfloorPoly (allResTower L m ((n : ZMod D).val)) D ((n : ZMod D).val)).eval (n : ℚ)⌋,
    floorFamily_isQuasiPoly hDpos
      (fun r => bfloorPoly (allResTower L m r.val) D r.val), ?_⟩
  -- The finitely many per-class stability statements.
  have key : ∀ r ∈ Finset.range D, ∀ᶠ n : ℕ in atTop,
      n ≡ r [MOD D] →
        realPQ m (a n) = ((bfloorVal (allResTower L m r) D r n : ℚ) : ℝ) := by
    intro r hr
    have hrlt : r < D := Finset.mem_range.1 hr
    have hstab := (allResBranch L r).per_residue_stability hL a hgov m m le_rfl
    rw [allResBranch_Ds, allResBranch_b, allResBranch_tower] at hstab
    simp only [allResThread] at hstab
    rw [← hDdef] at hstab
    rw [Nat.mod_eq_of_lt hrlt] at hstab
    exact hstab
  have hall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.range D,
      n ≡ r [MOD D] →
        realPQ m (a n) = ((bfloorVal (allResTower L m r) D r n : ℚ) : ℝ) :=
    (Finset.eventually_all (Finset.range D)).2 key
  filter_upwards [hall, eventually_ge_atTop 1] with n hn hn1
  have hr : n % D ∈ Finset.range D := Finset.mem_range.2 (Nat.mod_lt _ hDpos)
  have hmod : n ≡ n % D [MOD D] := (Nat.mod_modEq n D).symm
  have heq := hn (n % D) hr hmod
  have hval : ((n : ZMod D).val) = n % D := by rw [ZMod.val_natCast]
  rw [heq, Rat.floor_cast, hval, ← bfloorVal_eq_bfloorPoly_eval]
end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.PQStructureForwardCanonical
   ###################################################################### -/
section
/-!
# The canonical forward statement (corrected Definition 3.2, all residues)

This file merges the two orthogonal forward strengthenings already in the sorry-free
build into a single canonical statement:

* `realPQ_floor_isQuasiPoly_of_governs` (`PQStructureAllResidues.lean`) — **all** residues,
  one modulus, at each fixed depth, but only in `IsQuasiPoly` floor form;
* `realPQ_corrected_def_3_2_forward` (`PQStructure.lean`) — the exact per-class `ℚ[X]`
  partial-quotient polynomial together with integrality and the √2-excluding
  degree-growth clause (C), but on a **single** adapted class.

The result `realPQ_forward_corrected_allResidues` records both at once: for `a` governed by
an irrational `L` (covering every flagship example — `R_N`, `cos(1/n)`, `((n+1)/n)^α`),
at every depth and on **every** residue class the depth-`m` real partial quotient is
eventually **exactly** a genuine per-class polynomial `p m r ∈ ℚ[X]`, each integer-valued
on its class, with condition (C) holding along every coherent residue thread.

This is the canonical *forward* image landing in the corrected Definition 3.2 space, at
all residues.  It is strictly the forward direction (governance ⟹ partial-quotient
structure) for a single irrational `L`; it is independent of, and must not be conflated
with, the converse bridge obligations (P4/P5 in `MainTheoremBridge.lean`).

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-
**Canonical forward result — corrected Definition 3.2, all residues.**
For `a` governed by an irrational `L`, there is a modulus schedule `D` and a
per-residue-class family of polynomials `p m : ZMod (D m) → ℚ[X]` such that:

* **(A) exact, all residues** — on every class `r (mod D m)` the depth-`m` partial
  quotient is eventually `(p m r).eval n` (not merely a quasi-polynomial floor);
* **(integrality)** — each `p m r` is integer-valued on its class;
* **(C) degree growth** — along every coherent residue thread `β` (i.e. `β.Ds = D`) the
  degrees `∑_{j≤M} deg (p j (β.b j))` grow without bound (the √2-excluding clause).

The `IsQuasiPoly` shadow of (A) at a fixed depth is
`realPQ_floor_isQuasiPoly_of_governs`; this statement additionally records exactness,
integrality, and (C) uniformly over residues.
-/
theorem realPQ_forward_corrected_allResidues
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) :
    ∃ (D : ℕ → ℕ) (p : ∀ m, ZMod (D m) → Polynomial ℚ),
      (∀ m, 0 < D m) ∧
      (∀ m, D m ∣ D (m + 1)) ∧
      -- (A) exact per-class polynomial equality, at ALL residues:
      (∀ m (r : ZMod (D m)), ∀ᶠ n : ℕ in atTop,
          ((n : ℕ) : ZMod (D m)) = r →
            realPQ m (a n) = (((p m r).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) ∧
      -- (integrality) each per-class polynomial is integer-valued on its class:
      (∀ m (r : ZMod (D m)) (n : ℕ), 1 ≤ n → ((n : ℕ) : ZMod (D m)) = r →
          ∃ z : ℤ, (p m r).eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
      -- (C) degree growth along every coherent thread (β.Ds = D):
      (∀ β : BranchDatum L, (∀ m, β.Ds m = D m) → ∀ B : ℕ, ∃ M : ℕ,
          B ≤ ∑ j ∈ Finset.range (M + 1),
                (p j (((β.b j : ℕ) : ZMod (D j)))).natDegree) := by
  use allResModulus L, fun m r => bfloorPoly ( allResTower L m r.val ) ( allResModulus L m ) r.val; simp_all +decide [ allResModulus_pos ] ;
  refine' ⟨ allResModulus_dvd_succ L, _, _, _ ⟩;
  · intro m r
    have hstab := (allResBranch L r.val).per_residue_stability hL a hgov m m le_rfl
    simp [allResBranch_Ds, allResBranch_b, allResBranch_tower] at hstab;
    obtain ⟨ N, hN ⟩ := hstab; use N; intro n hn hn'; specialize hN n hn; simp_all +decide [ allResThread, Nat.ModEq ] ;
    convert hN _ using 1;
    · rw [ Nat.mod_eq_of_lt ( show r.val < allResModulus L m from _ ) ];
      · rw [ bfloorVal_eq_bfloorPoly_eval ];
      · convert r.val_lt;
        exact ⟨ ne_of_gt ( allResModulus_pos L m ) ⟩;
    · rw [ ← ZMod.natCast_eq_natCast_iff' ] ; aesop;
  · intro m r n hn hr; have := bfloorVal_intVal ( allResTower_isFloorPeriod L m r.val ) r.val hn; simp_all +decide [ bfloorVal_eq_bfloorPoly_eval ] ;
    haveI : NeZero ( allResModulus L m ) := ⟨ ne_of_gt ( allResModulus_pos L m ) ⟩ ; simp_all +decide [ ← ZMod.natCast_eq_natCast_iff ] ;
  · intro β hβ B
    obtain ⟨M, hM⟩ := branch_degree_growth hL β B
    use M
    have h_sum : ∑ j ∈ Finset.range (M + 1), (bfloorPoly (allResTower L j (β.b j % allResModulus L j)) (allResModulus L j) (β.b j % allResModulus L j)).natDegree = ∑ j ∈ Finset.range (M + 1), (bfloorPoly (β.tower j) (β.Ds j) (β.b j)).natDegree := by
      apply Finset.sum_congr rfl
      intro j hj
      have h_eq : β.tower j = allResTower L j (β.b j % allResModulus L j) := by
        induction' j with j ih;
        · simp +decide [ BranchDatum.tower, allResTower ];
          simp +decide [ btower, allResData ];
        · convert congr_arg ( fun x => bgauss x ( allResModulus L j ) ( β.b j % allResModulus L j ) ) ( ih ( Finset.mem_range.mpr ( Nat.lt_of_succ_lt ( Finset.mem_range.mp hj ) ) ) ) using 1;
          · rw [ ← hβ ];
            convert congr_arg ( fun x => bgauss x ( β.Ds j ) ( β.b j ) ) ( show β.tower j = β.tower j from rfl ) using 1;
            unfold bgauss; simp +decide [ bfract ] ;
            unfold bconst bcorr; simp +decide ;
            unfold bconst; simp +decide ;
            norm_cast;
          · rw [ allResTower_succ ];
            rw [ Nat.mod_mod_of_dvd _ ( allResModulus_dvd_succ L j ) ];
            rw [ show β.b ( j + 1 ) % allResModulus L j = β.b j % allResModulus L j from ?_ ];
            exact β.hcoh j |> fun h => by simpa [ hβ ] using h;
      simp [h_eq, hβ];
      unfold bfloorPoly; simp +decide [ bconst, bcorr ] ;
      convert rfl
    rw [h_sum] at *; exact hM;

/-- The `IsQuasiPoly` corollary (fixed depth) is the existing all-residues theorem;
recorded here so the canonical statement and its quasi-polynomial shadow sit together. -/
theorem realPQ_forward_isQuasiPoly
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) (m : ℕ) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧ (∀ᶠ n : ℕ in atTop, ⌊realPQ m (a n)⌋ = g n) :=
  realPQ_floor_isQuasiPoly_of_governs hL a hgov m

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section8Growth
   ###################################################################### -/
section
/-!
# Section 8.1 / 8.3 — the growth compactification `βℕ ∖ ℤ⁺` via ultrafilter limits

The abstract Section 8 theorem (`RequestProject.QPCF.Section8`, `governingCompactIso`) covers
any compactification of `ℕ` into which the naturals map with a *clustering* evaluation map
`ev : ℕ → Y` (so `Ẑ` and the Beatty circle qualify).  The **Stone–Čech growth**
`βℕ ∖ ℤ⁺` (§8.1) and, more generally, the Stone space `γℕ(B) ∖ ℤ⁺` of a governing Boolean
algebra `B` (§8.3) do **not** fit that framework: in `βℕ` the naturals are *isolated*
points, so there is no clustering `ev`.  The paper handles this by passing to the growth,
whose points are the **non-principal ultrafilters** on `ℤ⁺`, and by defining the governing
family through **ultrafilter limits**.

This file builds exactly that framework and proves the isomorphism

`S/∼ ≅ C(βℕ ∖ ℤ⁺, ℚ((t)))`.

The key ingredients:

* `ulimQ U φ` — the ultrafilter limit along `U` of a finitely-valued `φ : ℕ → ℚ`.
* `TameFamily` — a "profinite" family `g : ℕ → ℚ((t))` of local Laurent data whose
  coefficients are each finitely valued, with a uniform lower order bound.
* `ulimSeries U T` — the ultrafilter-limit Laurent series, continuous in `U`.
* `Growth` — the growth `βℕ ∖ ℤ⁺`, the compact space of non-principal ultrafilters.
* `GovU` — ultrafilter governance: `a n - ∑_{k≤N} (g n)_k n^{-k} = O(n^{-(N+1)})`.
* `governingGrowthIso` — the ring isomorphism `S/∼ ≅ C(Growth, ℚ((t)))`.
-/

set_option maxHeartbeats 2000000

namespace QPCF
namespace GrowthCompactification

open HahnSeries Filter Topology Classical
open scoped LaurentSeries WithZero
open WithZero

/-! ## Ultrafilter limits of finitely-valued rational functions -/

/-- The ultrafilter limit along `U` of a rational-valued function `φ`.  When `φ` takes
finitely many values, this is the unique value whose fiber lies in `U`; otherwise it is a
junk value `0`. -/
noncomputable def ulimQ (U : Ultrafilter ℕ) (φ : ℕ → ℚ) : ℚ :=
  if h : ∃ v : ℚ, φ ⁻¹' {v} ∈ U then h.choose else 0

/-
If some fiber of `φ` lies in `U`, then `ulimQ U φ` is that value.
-/
theorem ulimQ_eq (U : Ultrafilter ℕ) {φ : ℕ → ℚ} {v : ℚ} (h : φ ⁻¹' {v} ∈ U) :
    ulimQ U φ = v := by
  unfold ulimQ;
  split_ifs with h';
  · by_contra h_neq;
    have := U.inter_mem h ( h'.choose_spec ) ; simp_all +decide [ Set.preimage ] ;
    exact absurd ( U.inter_mem this h ) ( by rw [ show { x | φ x = _ } ∩ { x | φ x = v } = ∅ by ext x; aesop ] ; exact Filter.empty_notMem _ );
  · exact False.elim <| h' ⟨ v, h ⟩

/-
For a finitely-valued `φ`, the fiber of `ulimQ U φ` lies in `U`.
-/
theorem ulimQ_mem (U : Ultrafilter ℕ) {φ : ℕ → ℚ} (hfin : (Set.range φ).Finite) :
    φ ⁻¹' {ulimQ U φ} ∈ U := by
  have h_exists_v : ∃ v : ℚ, φ ⁻¹' {v} ∈ U := by
    have h_union : (⋃ v ∈ hfin.toFinset, φ ⁻¹' {v}) ∈ U := by
      convert U.univ_mem using 1 ; ext ; aesop;
    contrapose! h_union;
    induction hfin.toFinset using Finset.induction <;> simp_all +decide [ Set.union_comm ];
  have := h_exists_v.choose_spec;
  unfold QPCF.GrowthCompactification.ulimQ; aesop;

/-
The ultrafilter limit at a principal ultrafilter `pure n` is the value at `n`.
-/
theorem ulimQ_pure (n : ℕ) (φ : ℕ → ℚ) : ulimQ (pure n) φ = φ n := by
  exact ulimQ_eq _ ( Ultrafilter.mem_pure.mpr rfl )

/-! ## Tame families of local Laurent data -/

/-- A **tame family** of local Laurent data: a family `g : ℕ → ℚ((t))` whose coefficients
are each finitely-valued (`coeff_fin`) and which has a uniform lower bound `L` on the
`t`-adic order (`order_bound`).  These are exactly the families for which the ultrafilter
limit is a well-defined Laurent series, and they encode "governance by finitely many
polynomials per depth" (§8.1). -/
structure TameFamily where
  /-- the local Laurent datum at each `n`. -/
  g : ℕ → ℚ⸨X⸩
  /-- uniform lower bound on the `t`-adic order. -/
  L : ℤ
  /-- coefficients below `L` vanish, uniformly in `n`. -/
  order_bound : ∀ n : ℕ, ∀ k : ℤ, k < L → (g n).coeff k = 0
  /-- each coefficient is finitely-valued across `n`. -/
  coeff_fin : ∀ k : ℤ, (Set.range (fun n => (g n).coeff k)).Finite

namespace TameFamily

/-- The coefficient function `n ↦ (g n).coeff k` of a tame family, as a `ℕ → ℚ`. -/
def coeffFun (T : TameFamily) (k : ℤ) : ℕ → ℚ := fun n => (T.g n).coeff k

theorem coeffFun_below (T : TameFamily) {k : ℤ} (hk : k < T.L) (n : ℕ) :
    T.coeffFun k n = 0 := T.order_bound n k hk

/-
The support of the ultrafilter-limit coefficient function is bounded below by `L`.
-/
theorem ulim_coeff_below (T : TameFamily) (U : Ultrafilter ℕ) {k : ℤ} (hk : k < T.L) :
    ulimQ U (T.coeffFun k) = 0 := by
  convert ulimQ_eq U _;
  exact Filter.mem_of_superset ( Filter.univ_mem ) fun x hx => by simpa using T.coeffFun_below hk x;

end TameFamily

/-
The **ultrafilter-limit Laurent series** of a tame family `T` along `U`: its `k`-th
coefficient is the ultrafilter limit of the `k`-th coefficients of `g`.
-/
noncomputable def ulimSeries (U : Ultrafilter ℕ) (T : TameFamily) : ℚ⸨X⸩ :=
  { coeff := fun k => ulimQ U (T.coeffFun k)
    isPWO_support' := by
      have h_support_subset : Function.support (fun k => ulimQ U (T.coeffFun k)) ⊆ Set.Ici T.L := by
        intro k hk; contrapose! hk; simp_all +decide [ TameFamily.ulim_coeff_below ] ;
      refine' Set.IsPWO.mono _ h_support_subset;
      simp +decide [ Set.IsPWO ];
      intro f;
      by_contra! h;
      -- Since $f$ is strictly decreasing and bounded below by $T.L$, it must be finite.
      have h_finite : Set.Finite (Set.range (fun n => (f n).val)) := by
        exact Set.Finite.subset ( Set.finite_Icc ( T.L ) ( f 0 ) ) ( Set.range_subset_iff.mpr fun n => ⟨ f n |>.2, by exact Nat.recOn n ( by norm_num ) fun n ihn => by exact le_trans ( le_of_not_ge fun hnn => h _ _ n.lt_succ_self hnn ) ihn ⟩ );
      exact h_finite.not_infinite <| Set.infinite_range_of_injective ( StrictAnti.injective <| strictAnti_nat_of_succ_lt fun n => lt_of_not_ge fun hn => h _ _ n.lt_succ_self hn ) }

@[simp] theorem ulimSeries_coeff (U : Ultrafilter ℕ) (T : TameFamily) (k : ℤ) :
    (ulimSeries U T).coeff k = ulimQ U (T.coeffFun k) := rfl

/-
The ultrafilter-limit series at a principal ultrafilter `pure n` is the local datum
`g n`.
-/
theorem ulimSeries_pure (n : ℕ) (T : TameFamily) : ulimSeries (pure n) T = T.g n := by
  ext k; simp [ulimSeries, TameFamily.coeffFun];
  convert ulimQ_pure n ( T.coeffFun k ) using 1

/-
For a finitely-valued `φ`, the fiber `{U | ulimQ U φ = ulimQ U₀ φ}` is a neighbourhood
of `U₀`; equivalently `U ↦ ulimQ U φ` is locally constant.
-/
theorem ulimQ_fiber_mem_nhds (U₀ : Ultrafilter ℕ) {φ : ℕ → ℚ} (hfin : (Set.range φ).Finite) :
    {U : Ultrafilter ℕ | ulimQ U φ = ulimQ U₀ φ} ∈ 𝓝 U₀ := by
  have h_preimage : {U : Ultrafilter ℕ | φ ⁻¹' {ulimQ U₀ φ} ∈ U} ∈ nhds U₀ := by
    convert ultrafilter_isOpen_basic _ |> IsOpen.mem_nhds <| ?_ using 1;
    convert ulimQ_mem U₀ hfin using 1;
  filter_upwards [ h_preimage ] with U hU using by rw [ QPCF.GrowthCompactification.ulimQ_eq U hU ] ;

/-
The map `U ↦ ulimSeries U T` is continuous on all of `Ultrafilter ℕ`.
-/
theorem ulimSeries_continuous (T : TameFamily) :
    Continuous (fun U : Ultrafilter ℕ => ulimSeries U T) := by
  refine' continuous_iff_continuousAt.mpr _;
  intro U₀
  have h_basis : ∀ D : ℤ, {U : Ultrafilter ℕ | ulimSeries U T ∈ {y | Valued.v (y - ulimSeries U₀ T) ≤ WithZero.exp (-D)}} ∈ nhds U₀ := by
    intro D
    have h_preimage : {U : Ultrafilter ℕ | ∀ k : ℤ, k < D → (ulimSeries U T).coeff k = (ulimSeries U₀ T).coeff k} ∈ nhds U₀ := by
      have h_preimage : {U : Ultrafilter ℕ | ∀ k ∈ Finset.Ico T.L D, ulimQ U (T.coeffFun k) = ulimQ U₀ (T.coeffFun k)} ∈ nhds U₀ := by
        have h_inter : ∀ k ∈ Finset.Ico T.L D, {U : Ultrafilter ℕ | ulimQ U (T.coeffFun k) = ulimQ U₀ (T.coeffFun k)} ∈ nhds U₀ := by
          exact fun k hk => ulimQ_fiber_mem_nhds U₀ ( T.coeff_fin k );
        convert Filter.inter_mem ( Filter.univ_mem ) ( Filter.biInter_mem ( Finset.finite_toSet ( Finset.Ico T.L D ) ) |>.2 h_inter ) using 1 ; aesop;
      refine' Filter.mem_of_superset h_preimage _;
      intro U hU k hk; by_cases hk' : k < T.L <;> simp_all +decide [ TameFamily.ulim_coeff_below ] ;
    refine' Filter.mem_of_superset h_preimage _;
    intro U hU;
    convert LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℚ |>.2 _ using 1;
    aesop;
  rw [ ContinuousAt ];
  intro s hs;
  rw [ Valued.mem_nhds ] at hs;
  obtain ⟨ γ, hγ ⟩ := hs;
  -- Since γ is a unit in the multiplicative group of integers, we can find an integer D such that exp(-D) < γ.
  obtain ⟨D, hD⟩ : ∃ D : ℤ, WithZero.exp (-D) < γ := by
    rcases γ with ⟨ γ, γ', hγ, hγ' ⟩;
    rcases γ with ( _ | γ ) <;> rcases γ' with ( _ | γ' ) <;> norm_cast;
    use -γ.toAdd + 1;
    exact WithZero.coe_lt_coe.mpr ( by simp +decide [ exp ] );
  exact Filter.mem_of_superset ( h_basis D ) fun U hU => hγ <| lt_of_le_of_lt hU hD

/-! ## The growth `βℕ ∖ ℤ⁺` -/

/-- An ultrafilter is a **growth point** (non-principal) iff it contains the cofinite
filter, i.e. `U ≤ cofinite` in the filter order.  Equivalently, every set it contains is
infinite. -/
def IsGrowth (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ (Filter.cofinite : Filter ℕ)

/-
Every set belonging to a growth ultrafilter is infinite.
-/
theorem IsGrowth.infinite_of_mem {U : Ultrafilter ℕ} (hU : IsGrowth U) {s : Set ℕ}
    (hs : s ∈ U) : s.Infinite := by
  by_contra h_finite;
  simp_all +decide [ IsGrowth ];
  exact absurd ( hU ( h_finite.compl_mem_cofinite ) ) ( by aesop )

/-
Every infinite subset of `ℕ` is contained in some growth ultrafilter.
-/
theorem exists_growth_ultrafilter {s : Set ℕ} (hs : s.Infinite) :
    ∃ U : Ultrafilter ℕ, IsGrowth U ∧ s ∈ U := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, U ≤ (Filter.cofinite : Filter ℕ) ⊓ Filter.principal s := by
    convert Ultrafilter.exists_le _;
    exact Filter.cofinite_inf_principal_neBot_iff.mpr hs;
  exact ⟨ U, hU.trans inf_le_left, hU.trans inf_le_right |> fun h => h <| Filter.mem_principal_self s ⟩

/-
The set of growth points is closed in `Ultrafilter ℕ`.
-/
theorem isClosed_isGrowth : IsClosed {U : Ultrafilter ℕ | IsGrowth U} := by
  -- The set of growth points is the complement of the set of non-growth points, which is open.
  have h_compl : {U : Ultrafilter ℕ | IsGrowth U} = ⋂ (s : Set ℕ) (_ : s.Finite), {U : Ultrafilter ℕ | sᶜ ∈ U} := by
    ext U; simp [IsGrowth];
    simp +decide [ Filter.le_def, Set.Finite ];
    constructor <;> intro h x hx <;> specialize h xᶜ <;> aesop;
  exact h_compl ▸ isClosed_iInter fun s => isClosed_iInter fun hs => ultrafilter_isClosed_basic _

/-- **The growth `βℕ ∖ ℤ⁺`** as a subspace of `Ultrafilter ℕ`. -/
def Growth : Type := {U : Ultrafilter ℕ // IsGrowth U}

noncomputable instance : TopologicalSpace Growth := by
  unfold Growth; infer_instance

instance : CompactSpace Growth := by
  convert isCompact_iff_compactSpace.mp ( isClosed_isGrowth.isCompact ) using 1

instance : T2Space Growth := by
  unfold Growth; infer_instance

/-- The continuous family over the growth attached to a tame family. -/
noncomputable def ulimFamily (T : TameFamily) : C(Growth, ℚ⸨X⸩) where
  toFun := fun U => ulimSeries U.1 T
  continuous_toFun := by
    unfold Growth
    exact (ulimSeries_continuous T).comp continuous_subtype_val

@[simp] theorem ulimFamily_apply (T : TameFamily) (U : Growth) :
    ulimFamily T U = ulimSeries U.1 T := rfl


/-! ## The governing isomorphism over the growth (§8.1 / §8.3)

We now assemble the isomorphism `S/∼ ≅ C(Growth, ℚ((t)))`.  The entire closure/realizability
analysis of the abstract Section 8 theorem applies verbatim with `Y = Ultrafilter ℕ` (which is
compact) and `ev = pure`, since `Compactification.GovC pure F a` is governance of `a` by the
βℕ-family `F` and `F (pure n)` is exactly the local Laurent datum at `n`.  The *only* place the
abstract theorem needed clustering was **uniqueness**; here we replace that argument with
ultrafilter limits on the growth, where the naturals — although isolated in βℕ — still
determine the family through their ultrafilter limits. -/

/-- The evaluation map: the naturals as principal ultrafilters. -/
abbrev EV : ℕ → Ultrafilter ℕ := pure

/-- The inclusion of the growth into `Ultrafilter ℕ`. -/
def iota : C(Growth, Ultrafilter ℕ) :=
  ⟨Subtype.val, by unfold Growth; exact continuous_subtype_val⟩

@[simp] theorem iota_apply (U : Growth) : iota U = U.1 := rfl

/-- Restriction of a continuous family from `βℕ` to the growth. -/
noncomputable def restrict (F : C(Ultrafilter ℕ, ℚ⸨X⸩)) : C(Growth, ℚ⸨X⸩) := F.comp iota

@[simp] theorem restrict_apply (F : C(Ultrafilter ℕ, ℚ⸨X⸩)) (U : Growth) :
    restrict F U = F U.1 := rfl

theorem restrict_add (F G : C(Ultrafilter ℕ, ℚ⸨X⸩)) :
    restrict (F + G) = restrict F + restrict G := by ext U; simp

theorem restrict_mul (F G : C(Ultrafilter ℕ, ℚ⸨X⸩)) :
    restrict (F * G) = restrict F * restrict G := by ext U; simp

theorem restrict_one : restrict (1 : C(Ultrafilter ℕ, ℚ⸨X⸩)) = 1 := by ext U; simp

/-! ### Coefficient extraction is locally constant -/

/-- Coefficient extraction `f ↦ f.coeff k` is locally constant on `ℚ((t))`. -/
theorem coeff_isLocallyConstant (k : ℤ) :
    IsLocallyConstant (fun f : ℚ⸨X⸩ => f.coeff k) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro f
  filter_upwards [QPCF.coeff_fiber_nhds k f] with g hg using hg

/-- For a continuous family `H` over `βℕ`, the `k`-th coefficients along the naturals take
finitely many values. -/
theorem coeff_comp_pure_finite (H : C(Ultrafilter ℕ, ℚ⸨X⸩)) (k : ℤ) :
    (Set.range (fun n => (H (pure n)).coeff k)).Finite := by
  have hlc : IsLocallyConstant (fun U : Ultrafilter ℕ => (H U).coeff k) :=
    (coeff_isLocallyConstant k).comp_continuous H.continuous
  exact hlc.range_finite.subset (by rintro _ ⟨n, rfl⟩; exact ⟨pure n, rfl⟩)

/-
**The bridge to ultrafilter limits.**  For a continuous family `H` over `βℕ`, the value
of `H` at any ultrafilter `U` is the ultrafilter limit of its coefficients along the
naturals.
-/
theorem coeff_at_growth_eq_ulim (H : C(Ultrafilter ℕ, ℚ⸨X⸩)) (U : Ultrafilter ℕ) (k : ℤ) :
    (H U).coeff k = ulimQ U (fun n => (H (pure n)).coeff k) := by
  have h_coeff_eq : ∃ s : Set ℕ, s ∈ U ∧ ∀ n ∈ s, (H (pure n)).coeff k = (H U).coeff k := by
    have h_coeff_eq : ∃ s : Set (Ultrafilter ℕ), s ∈ nhds U ∧ ∀ U' ∈ s, (H U').coeff k = (H U).coeff k := by
      convert QPCF.coeff_fiber_nhds k ( H U ) using 1;
      constructor <;> intro h;
      · convert QPCF.coeff_fiber_nhds k ( H U ) using 1;
      · exact ⟨ _, H.continuous.tendsto U h, fun U' hU' => hU' ⟩;
    obtain ⟨ s, hs₁, hs₂ ⟩ := h_coeff_eq;
    rw [ ultrafilterBasis_is_basis.mem_nhds_iff ] at hs₁;
    obtain ⟨ t, ht₁, ht₂, ht₃ ⟩ := hs₁; obtain ⟨ s, rfl ⟩ := ht₁; use s; aesop;
  exact Eq.symm ( ulimQ_eq U <| Filter.mem_of_superset h_coeff_eq.choose_spec.1 h_coeff_eq.choose_spec.2 )

/-! ### Uniqueness on the growth (replacing clustering) -/

/-
**The analytic core of uniqueness on the growth.**  If the truncated Poincaré sums of a
continuous family `H` along `ℕ` are `O(n^{-(N+1)})` at every order `N`, then `H` vanishes on
the whole growth.
-/
theorem zero_on_growth_of_govNull (H : C(Ultrafilter ℕ, ℚ⸨X⸩))
    (hN : ∀ N : ℤ, BigOpow (fun n => pval (H (pure n)) N n) (-(N + 1))) :
    ∀ U : Growth, H U.1 = 0 := by
  intro U
  by_contra h_nonzero
  obtain ⟨k₀, c, hc⟩ : ∃ k₀ : ℤ, ∃ c : ℚ, c ≠ 0 ∧ (H U.1).coeff k₀ = c ∧ ∀ j : ℤ, j < k₀ → (H U.1).coeff j = 0 := by
    use (H U.1).order, (H U.1).coeff (H U.1).order;
    exact ⟨ HahnSeries.coeff_order_ne_zero h_nonzero, rfl, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj ⟩;
  -- By `ulimQ_mem`, the fiber `{n | coeffFun_{k₀} n = c} ∈ u`.
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S ∈ U.1 ∧ ∀ n ∈ S, (H (pure n)).coeff k₀ = c ∧ ∀ j ∈ Finset.Ico (Compactification.order_uniform_bound H).choose k₀, (H (pure n)).coeff j = 0 := by
    have h_fiber : ∀ j ∈ Finset.Ico (Compactification.order_uniform_bound H).choose k₀, {n : ℕ | (H (pure n)).coeff j = 0} ∈ U.1 := by
      intro j hj
      have h_ulim_zero : ulimQ U.1 (fun n => (H (pure n)).coeff j) = 0 := by
        rw [ ← coeff_at_growth_eq_ulim H U.1 j, hc.2.2 j ( Finset.mem_Ico.mp hj |>.2 ) ];
      convert QPCF.GrowthCompactification.ulimQ_mem U.1 ( QPCF.GrowthCompactification.coeff_comp_pure_finite H j ) using 1 ; aesop;
    have h_fiber_k₀ : {n : ℕ | (H (pure n)).coeff k₀ = c} ∈ U.1 := by
      have := coeff_at_growth_eq_ulim H U.1 k₀;
      have := ulimQ_mem U.1 ( QPCF.GrowthCompactification.coeff_comp_pure_finite H k₀ ) ; aesop;
    have h_fiber_inter : ⋂ j ∈ Finset.Ico (Compactification.order_uniform_bound H).choose k₀, {n : ℕ | (H (pure n)).coeff j = 0} ∈ U.1 := by
      convert U.1.biInter_mem ( Finset.finite_toSet ( Finset.Ico ( Compactification.order_uniform_bound H ).choose k₀ ) ) |>.2 h_fiber using 1;
    exact ⟨ _, Filter.inter_mem h_fiber_k₀ h_fiber_inter, fun n hn => ⟨ hn.1, fun j hj => Set.mem_iInter₂.mp hn.2 j hj ⟩ ⟩;
  -- For `n ∈ S` with `n ≥ 1`: all coefficients of `H (pure n)` below `k₀` vanish and the `k₀`-th coefficient is `c`.
  have h_pval : ∀ n ∈ S, n ≥ 1 → pval (H (pure n)) k₀ n = c * (n : ℝ) ^ (-k₀) := by
    intro n hn hn'; rw [ pval_eq_finset_sum ] ; simp_all +decide [ Finset.sum_ite ] ;
    rw [ Finset.sum_eq_single k₀ ] <;> simp_all +decide [ Finset.sum_ite ];
    · grind +qlia;
    · intro hk₀; have := HahnSeries.order_le_of_coeff_ne_zero ( show ( H ( pure n ) ).coeff k₀ ≠ 0 from by aesop ) ; linarith;
  -- The hypothesis `hN` at order `k₀` gives a constant `C` with `|pval (H (pure n)) k₀ n| ≤ C * n^(-(k₀+1))` eventually.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, |pval (H (pure n)) k₀ n| ≤ C * (n : ℝ) ^ (-(k₀ + 1)) := by
    exact hN k₀;
  -- Combined with the previous line, `|c| * n ≤ C` for the infinitely many large `n ∈ S`, contradicting that `|c| > 0` and `n → ∞`.
  have h_contradiction : ∀ᶠ n in atTop, n ∈ S → |(c : ℝ)| * (n : ℝ) ≤ C := by
    filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' ; intro hn'' ; specialize h_pval n hn'' hn' ; simp_all +decide [ abs_mul, abs_of_nonneg, Real.rpow_add, Real.rpow_neg ] ;
    convert mul_le_mul_of_nonneg_right hn ( show ( 0 : ℝ ) ≤ n ^ ( k₀ + 1 ) by positivity ) using 1 <;> ring;
    · rw [ mul_assoc, ← zpow_neg, ← zpow_add₀ ( by positivity ) ] ; norm_num;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring ; norm_num;
  have h_inf : Set.Infinite S := by
    exact U.2.infinite_of_mem hS.1;
  obtain ⟨ N, hN ⟩ := Filter.eventually_atTop.mp h_contradiction;
  exact absurd ( h_inf.exists_gt ( ⌈C / |(c : ℝ)|⌉₊ + N ) ) ( by rintro ⟨ n, hn₁, hn₂ ⟩ ; nlinarith [ Nat.le_ceil ( C / |(c : ℝ)| ), hN n ( by linarith ) hn₁, abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ), mul_div_cancel₀ C ( ne_of_gt ( abs_pos.mpr ( show ( c : ℝ ) ≠ 0 by simpa using hc.1 ) ) ), show ( n : ℝ ) ≥ ⌈C / |(c : ℝ)|⌉₊ + N + 1 by exact_mod_cast hn₂ ] )

/-
If a continuous family `H` vanishes on the growth, then each of its coefficients along
the naturals is eventually zero.
-/
theorem eventually_coeff_zero_of_zero_on_growth (H : C(Ultrafilter ℕ, ℚ⸨X⸩))
    (h : ∀ U : Growth, H U.1 = 0) (k : ℤ) :
    ∀ᶠ n in atTop, (H (pure n)).coeff k = 0 := by
  by_contra h_contra;
  -- By `exists_growth_ultrafilter` there is a growth ultrafilter `U` with `{n | (H (pure n)).coeff k ≠ 0} ∈ U` and `IsGrowth U`.
  obtain ⟨U, hU_growth, hU_mem⟩ : ∃ U : Ultrafilter ℕ, IsGrowth U ∧ {n | (H (pure n)).coeff k ≠ 0} ∈ U := by
    apply exists_growth_ultrafilter;
    exact Set.infinite_of_not_bddAbove fun ⟨ M, hM ⟩ => h_contra <| Filter.eventually_atTop.mpr ⟨ M + 1, fun n hn => Classical.not_not.1 fun hnn => not_lt_of_ge ( hM hnn ) hn ⟩;
  -- Consider the growth point `⟨U, hU_growth⟩ : Growth`; by `h`, `H U = 0`, so `(H U).coeff k = 0`.
  have h_coeff_zero : (H U).coeff k = 0 := by
    exact congr_arg ( fun f => f.coeff k ) ( h ⟨ U, hU_growth ⟩ );
  have h_ulim_zero : ulimQ U (fun n => (H (pure n)).coeff k) = 0 := by
    rw [ ← h_coeff_zero, QPCF.GrowthCompactification.coeff_at_growth_eq_ulim ];
  have := ulimQ_mem U ( coeff_comp_pure_finite H k ) ; simp_all +decide [ Set.preimage ] ;
  exact absurd ( U.inter_mem hU_mem this ) ( by rw [ show { x | ¬ ( H ( pure x ) |> HahnSeries.coeff ) k = 0 } ∩ { x | ( H ( pure x ) |> HahnSeries.coeff ) k = 0 } = ∅ by ext; aesop ] ; exact Filter.empty_notMem _ )

/-
If a continuous family `H` vanishes on the growth, then its truncated Poincaré sums along
the naturals are eventually zero at each order.
-/
theorem pval_eventually_zero_of_zero_on_growth (H : C(Ultrafilter ℕ, ℚ⸨X⸩))
    (h : ∀ U : Growth, H U.1 = 0) (N : ℤ) :
    ∀ᶠ n in atTop, pval (H (pure n)) N n = 0 := by
  obtain ⟨ L, hL ⟩ := Compactification.order_uniform_bound H;
  -- For each $k \in \text{Finset.Icc } L N$, by `eventually_coeff_zero_of_zero_on_growth H h k`, there exists $N_k$ such that for all $n \geq N_k$, $(H (pure n)).coeff k = 0$.
  have h_coeff_zero : ∀ k ∈ Finset.Icc L N, ∃ Nk : ℕ, ∀ n ≥ Nk, (H (pure n)).coeff k = 0 := by
    exact fun k hk => Filter.eventually_atTop.mp ( eventually_coeff_zero_of_zero_on_growth H h k ) |> fun ⟨ Nk, hNk ⟩ => ⟨ Nk, fun n hn => hNk n hn ⟩;
  choose! Nk hNk using h_coeff_zero;
  refine' Filter.eventually_atTop.mpr ⟨ Finset.sup ( Finset.Icc L N ) Nk, fun n hn => _ ⟩ ; simp_all +decide [ pval_eq_finset_sum ] ;
  refine Finset.sum_eq_zero fun k hk => ?_ ; by_cases hk' : k < L <;> simp_all +decide [ Finset.mem_Icc ] ;

/-- **Two βℕ-families governing the same sequence agree on the growth.** -/
theorem restrict_eq_of_gov {F G : C(Ultrafilter ℕ, ℚ⸨X⸩)} {a : ℕ → ℝ}
    (hF : Compactification.GovC EV F a) (hG : Compactification.GovC EV G a) :
    restrict F = restrict G := by
  have hN : ∀ N : ℤ, BigOpow (fun n => pval ((F - G) (pure n)) N n) (-(N + 1)) := by
    intro N
    obtain ⟨C₁, hC₁⟩ := hF N
    obtain ⟨C₂, hC₂⟩ := hG N
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with n hn₁ hn₂
    have hpv : pval ((F - G) (pure n)) N n
        = pval (F (pure n)) N n - pval (G (pure n)) N n := by
      rw [ContinuousMap.sub_apply,
        show F (pure n) - G (pure n) = F (pure n) + (- G (pure n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv]
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    refine ⟨?_, ?_⟩
    · linarith [hn₁.1, hn₂.2]
    · linarith [hn₁.2, hn₂.1]
  have hz := zero_on_growth_of_govNull (F - G) hN
  refine ContinuousMap.ext fun U => ?_
  have hU := hz U
  rw [ContinuousMap.sub_apply] at hU
  rw [restrict_apply, restrict_apply, ← sub_eq_zero]
  exact hU

/-! ### Realizability: every continuous growth family is an ultrafilter-limit family -/

/-
Every clopen subset of `Ultrafilter ℕ` is a basic clopen `{U | s ∈ U}`.
-/
theorem clopen_eq_basic {C : Set (Ultrafilter ℕ)} (hC : IsClopen C) :
    ∃ s : Set ℕ, C = {U | s ∈ U} := by
  have hC_compact : IsCompact C := by
    exact hC.1.isCompact;
  obtain ⟨t, ht⟩ : ∃ t : Finset (Set ℕ), (∀ U ∈ C, ∃ s ∈ t, s ∈ U) ∧ (∀ s ∈ t, {U : Ultrafilter ℕ | s ∈ U} ⊆ C) := by
    have h_cover : ∀ U ∈ C, ∃ s : Set ℕ, s ∈ U ∧ {U' : Ultrafilter ℕ | s ∈ U'} ⊆ C := by
      intro U hU
      obtain ⟨s, hs⟩ : ∃ s : Set ℕ, s ∈ U ∧ {U' : Ultrafilter ℕ | s ∈ U'} ⊆ C := by
        have h_open : IsOpen C := hC.isOpen
        rw [ ultrafilterBasis_is_basis.isOpen_iff ] at h_open;
        obtain ⟨ t, ht₁, ht₂, ht₃ ⟩ := h_open U hU; obtain ⟨ s, rfl ⟩ := ht₁; exact ⟨ s, ht₂, ht₃ ⟩ ;
      exact ⟨s, hs⟩;
    choose! s hs₁ hs₂ using h_cover;
    have := hC_compact.elim_nhds_subcover ( fun U => { U' | s U ∈ U' } );
    simp_all +decide [ Set.subset_def, Set.mem_iUnion ];
    exact Exists.elim ( this fun U hU => IsOpen.mem_nhds ( ultrafilter_isOpen_basic _ ) ( hs₁ U hU ) ) fun t ht => ⟨ t.image s, fun U hU => by obtain ⟨ i, hi, hi' ⟩ := ht.2 U hU; aesop, fun s hs => by obtain ⟨ i, hi, rfl ⟩ := Finset.mem_image.mp hs; exact hs₂ i ( ht.1 i hi ) ⟩;
  refine' ⟨ ⋃ s ∈ t, s, Set.Subset.antisymm _ _ ⟩ <;> intro U <;> simp_all +decide [ Set.subset_def ];
  · exact fun hU => by obtain ⟨ s, hs₁, hs₂ ⟩ := ht.1 U hU; exact Filter.mem_of_superset hs₂ ( Set.subset_iUnion₂_of_subset s hs₁ ( Set.Subset.refl _ ) ) ;
  · intro hU;
    have h_union_mem : ∀ {S : Finset (Set ℕ)}, (⋃ s ∈ S, s) ∈ U → ∃ s ∈ S, s ∈ U := by
      intros S hS; induction S using Finset.induction <;> simp_all +decide [ Set.union_comm, Set.union_left_comm, Set.union_assoc ] ;
      grind;
    exact ht.2 _ ( h_union_mem hU |> Classical.choose_spec |> And.left ) _ ( h_union_mem hU |> Classical.choose_spec |> And.right )

/-
**Extension of a locally constant function from the growth to the naturals.**
-/
theorem exists_extend (φ : Growth → ℚ) (hlc : IsLocallyConstant φ) :
    ∃ ψ : ℕ → ℚ, (Set.range ψ).Finite ∧ ∀ U : Growth, ulimQ U.1 ψ = φ U := by
  -- Let `R := Set.range φ`, finite by `hlc.range_finite`; index by the fintype `I := ↥R` (or `Set.range φ` with its finiteness).
  set R := Set.range φ with hR_def
  have hR_finite : R.Finite := by
    exact hlc.range_finite
  set I := R with hI_def;
  -- Apply `exists_clopen_partition_of_clopen_cover` with `Z := Zfib`, `D i := Set.univ` (clopen), giving pairwise-disjoint clopens `C i` with `Zfib i ⊆ C i` and `⋃ D = univ ⊆ ⋃ C i`; so the `C i` are disjoint and cover `Ultrafilter ℕ`.
  obtain ⟨C, hC_clopen, hC_disjoint, hC_cover⟩ : ∃ C : I → Set (Ultrafilter ℕ), (∀ i, IsClopen (C i)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ⋃ i, C i = Set.univ ∧ ∀ i, (Subtype.val '' (φ ⁻¹' {i.1})) ⊆ C i := by
    have hZfib_compact : ∀ i : I, IsCompact (Subtype.val '' (φ ⁻¹' {i.1})) := by
      intro i
      have h_closed : IsClosed (φ ⁻¹' {i.1}) := by
        exact hlc.isClosed_fiber i.1;
      exact IsCompact.image ( h_closed.isCompact ) ( continuous_subtype_val );
    have := @exists_clopen_partition_of_clopen_cover;
    convert this ( fun i => IsCompact.isClosed ( hZfib_compact i ) ) ( fun i => isClopen_univ ) ( fun i => Set.subset_univ _ ) ( fun i j hij => ?_ ) using 1;
    · ext; simp [Set.PairwiseDisjoint];
      simp +decide [ Set.Pairwise, Set.PairwiseDisjoint ];
      exact fun _ => ⟨ fun h => ⟨ h.2.2, fun i hi => h.2.1, h.1 ⟩, fun h => ⟨ h.2.2, h.2.1 ( Classical.choose ( Set.nonempty_of_mem ( Set.mem_range_self ( Classical.choose ( show ∃ x : Growth, True from by
                                                                                                                                                                                obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, IsGrowth U := by
                                                                                                                                                                                  exact ⟨ Classical.choose ( exists_growth_ultrafilter ( Set.infinite_univ ) ), Classical.choose_spec ( exists_growth_ultrafilter ( Set.infinite_univ ) ) |>.1 ⟩;
                                                                                                                                                                                exact ⟨ ⟨ U, hU ⟩, trivial ⟩ ) ) ) ) ) ( Classical.choose_spec ( Set.nonempty_of_mem ( Set.mem_range_self ( Classical.choose ( show ∃ x : Growth, True from by
                                                                                                                                                                                                                                                                                                                        obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, IsGrowth U := by
                                                                                                                                                                                                                                                                                                                          exact ⟨ Classical.choose ( exists_growth_ultrafilter ( Set.infinite_univ ) ), Classical.choose_spec ( exists_growth_ultrafilter ( Set.infinite_univ ) ) |>.1 ⟩;
                                                                                                                                                                                                                                                                                                                        exact ⟨ ⟨ U, hU ⟩, trivial ⟩ ) ) ) ) ), h.1 ⟩ ⟩;
    · exact hR_finite.to_subtype;
    · grind +qlia;
  -- For each `i`, `clopen_eq_basic (hC := (C_clopen i))` gives `sᵢ : Set ℕ` with `C i = {U | sᵢ ∈ U}`.
  obtain ⟨s, hs⟩ : ∃ s : I → Set ℕ, ∀ i, C i = {U : Ultrafilter ℕ | s i ∈ U} := by
    exact ⟨ fun i => Classical.choose ( clopen_eq_basic ( hC_clopen i ) ), fun i => Classical.choose_spec ( clopen_eq_basic ( hC_clopen i ) ) ⟩;
  refine' ⟨ fun n => if h : ∃ i : I, n ∈ s i then h.choose.1 else 0, _, _ ⟩;
  · refine' Set.Finite.subset ( hR_finite.union ( Set.finite_singleton 0 ) ) _;
    rintro _ ⟨ n, rfl ⟩ ; by_cases h : ∃ i : I, n ∈ s i <;> simp +decide [ h ] ;
  · intro U
    obtain ⟨i, hi⟩ : ∃ i : I, U.1 ∈ C i ∧ U ∈ φ ⁻¹' {i.1} := by
      exact ⟨ ⟨ φ U, Set.mem_range_self U ⟩, hC_cover.2 _ <| Set.mem_image_of_mem _ <| Set.mem_preimage.mpr rfl, rfl ⟩;
    have h_s_i : s i ∈ U.1 := by
      aesop;
    have h_s_i_subset : ∀ n ∈ s i, (if h : ∃ i : I, n ∈ s i then h.choose.1 else 0) = i.1 := by
      intro n hn; split_ifs with h; have := h.choose_spec; simp_all +decide [ Set.disjoint_left ] ;
      · contrapose! hC_disjoint;
        use h.choose.1, h.choose.2.choose, h.choose.2.choose_spec, i.1, U, hi.2, hC_disjoint, pure n; aesop;
      · exact False.elim <| h ⟨ i, hn ⟩;
    convert ulimQ_eq U.1 _ using 1;
    exact Filter.mem_of_superset h_s_i fun n hn => by aesop;

/-
**Realizability.**  Every continuous family over the growth is the growth-restriction of
the ultrafilter-limit family of some tame family.
-/
theorem exists_tame (Fg : C(Growth, ℚ⸨X⸩)) :
    ∃ T : TameFamily, ∀ U : Growth, ulimSeries U.1 T = Fg U := by
  -- Obtain the uniform order bound L for Fg.
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ U : Growth, ∀ k : ℤ, k < L → (Fg U).coeff k = 0 := by
    convert Compactification.order_uniform_bound Fg using 1;
  -- Define Ψ(k, n) as the coefficient of X^k in Fg(U) for some U with n ∈ U.
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℤ → ℕ → ℚ, (∀ k : ℤ, (Set.range (Ψ k)).Finite) ∧ (∀ k : ℤ, ∀ U : Growth, ulimQ U.1 (Ψ k) = (Fg U).coeff k) ∧ (∀ k : ℤ, k < L → ∀ n : ℕ, Ψ k n = 0) := by
    have hΨ : ∀ k : ℤ, ∃ ψ : ℕ → ℚ, (Set.range ψ).Finite ∧ ∀ U : Growth, ulimQ U.1 ψ = (Fg U).coeff k := by
      intro k
      have h_locally_constant : IsLocallyConstant (fun U : Growth => (Fg U).coeff k) := by
        exact QPCF.GrowthCompactification.coeff_isLocallyConstant k |> IsLocallyConstant.comp_continuous <| Fg.continuous;
      have := exists_extend ( fun U : Growth => ( Fg U ).coeff k ) h_locally_constant; aesop;
    choose ψ hψ₁ hψ₂ using hΨ;
    use fun k => if k < L then fun _ => 0 else ψ k;
    refine' ⟨ _, _, _ ⟩;
    · intro k; by_cases hk : k < L <;> simp +decide [ hk, hψ₁ ] ;
    · intro k U; by_cases hk : k < L <;> simp +decide [ hk, hψ₂ ] ;
      rw [ hL U k hk, ulimQ_eq ] ; norm_num;
      exact Filter.univ_mem;
    · aesop;
  refine' ⟨ ⟨ fun n => ⟨ fun k => Ψ k n, _ ⟩, L, _, _ ⟩, _ ⟩;
  any_goals tauto;
  refine' Set.IsPWO.mono _ _;
  exact Set.Ici L;
  simp +decide [ Set.IsPWO ];
  intro f;
  by_contra! h;
  have h_finite : Set.Finite (Set.range (fun n => (f n).val)) := by
    exact Set.Finite.subset ( Set.finite_Icc L ( f 0 ) ) ( Set.range_subset_iff.mpr fun n => ⟨ f n |>.2, by exact Nat.recOn n ( by norm_num ) fun n ihn => by exact le_trans ( le_of_not_ge fun hnn => h _ _ n.lt_succ_self hnn ) ihn ⟩ );
  exact h_finite.not_infinite <| Set.infinite_range_of_injective ( StrictAnti.injective <| strictAnti_nat_of_succ_lt fun n => lt_of_not_ge fun hn => h _ _ n.lt_succ_self hn );
  exact fun k hk => le_of_not_gt fun hk' => hk <| hΨ.2.2 k hk' n
  generalize_proofs at *;
  intro U; ext k; simp +decide [ ulimSeries_coeff, hΨ.2.1 ] ;
  convert hΨ.2.1 k U using 1

/-! ### The isomorphism -/

/-- **The sequence space `S`** for the growth: real sequences governed by some continuous
family over `βℕ` (equivalently, by a tame family of local Laurent data). -/
noncomputable abbrev govSubringGrowth : Subring (ℕ → ℝ) := Compactification.govSubring EV

/-- The governing-family map to the growth: `a ↦ (its βℕ governing family) |_Growth`. -/
noncomputable def PhiFun (a : govSubringGrowth) : C(Growth, ℚ⸨X⸩) :=
  restrict (Compactification.govFamily EV a)

theorem PhiFun_eq {a : govSubringGrowth} {F : C(Ultrafilter ℕ, ℚ⸨X⸩)}
    (hF : Compactification.GovC EV F a.1) : PhiFun a = restrict F :=
  restrict_eq_of_gov (Compactification.govFamily_spec EV a) hF

/-- **The governing-family ring homomorphism `Φ : S → C(Growth, ℚ((t)))`.** -/
noncomputable def Phi : govSubringGrowth →+* C(Growth, ℚ⸨X⸩) where
  toFun := PhiFun
  map_one' := by
    have h := Compactification.GovC.one EV
    rw [PhiFun_eq (a := (1 : govSubringGrowth)) h, restrict_one]
  map_zero' := by
    have h := Compactification.GovC.zero EV
    rw [PhiFun_eq (a := (0 : govSubringGrowth)) h]; ext U; simp
  map_add' a b := by
    have h := Compactification.GovC.add EV (Compactification.govFamily_spec EV a)
      (Compactification.govFamily_spec EV b)
    rw [PhiFun_eq (a := a + b) h, restrict_add]; rfl
  map_mul' a b := by
    have h := Compactification.GovC.mul EV (Compactification.govFamily_spec EV a)
      (Compactification.govFamily_spec EV b)
    rw [PhiFun_eq (a := a * b) h, restrict_mul]; rfl

@[simp] theorem Phi_apply (a : govSubringGrowth) :
    Phi a = restrict (Compactification.govFamily EV a) := rfl

/-- **Surjectivity / realizability of `Φ`.** -/
theorem Phi_surjective : Function.Surjective Phi := by
  intro Fg
  obtain ⟨T, hT⟩ := exists_tame Fg
  set F : C(Ultrafilter ℕ, ℚ⸨X⸩) := ⟨fun U => ulimSeries U T, ulimSeries_continuous T⟩ with hF
  have hgov : Compactification.GovC EV F (fun n => borelSeq (T.g n) n) := by
    intro N
    have := Compactification.borel_diag_bigOpow EV F N
    simpa [F, ulimSeries_pure] using this
  refine ⟨⟨fun n => borelSeq (T.g n) n, ⟨F, hgov⟩⟩, ?_⟩
  rw [Phi_apply, restrict_eq_of_gov (Compactification.govFamily_spec EV _) hgov]
  refine ContinuousMap.ext fun U => ?_
  rw [restrict_apply]
  show ulimSeries U.1 T = Fg U
  exact hT U

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem Phi_eq_iff_asymEquiv (a b : govSubringGrowth) :
    Phi a = Phi b ↔ AsymEquiv a.1 b.1 := by
  constructor
  · intro h
    set F := Compactification.govFamily EV a with hFdef
    set G := Compactification.govFamily EV b with hGdef
    have hF : Compactification.GovC EV F a.1 := Compactification.govFamily_spec EV a
    have hG : Compactification.GovC EV G b.1 := Compactification.govFamily_spec EV b
    have hh : restrict F = restrict G := h
    have hzero : ∀ U : Growth, (F - G) U.1 = 0 := by
      intro U
      have hFU : F U.1 = G U.1 := by
        have := congrArg (fun φ => φ U) hh; simpa using this
      rw [ContinuousMap.sub_apply, hFU, sub_self]
    rw [AsymEquiv, negligible_iff_bigOpow]
    intro k
    obtain ⟨C₁, hC₁⟩ := hF (k - 1)
    obtain ⟨C₂, hC₂⟩ := hG (k - 1)
    have hpz := pval_eventually_zero_of_zero_on_growth (F - G) hzero (k - 1)
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hC₁, hC₂, hpz] with n hn₁ hn₂ hn₃
    have hpv : pval ((F - G) (pure n)) (k - 1) n
        = pval (F (pure n)) (k - 1) n - pval (G (pure n)) (k - 1) n := by
      rw [ContinuousMap.sub_apply,
        show F (pure n) - G (pure n) = F (pure n) + (- G (pure n)) from by ring,
        pval_add, pval_neg]; ring
    rw [hpv] at hn₃
    have hk : (-(k - 1 + 1) : ℤ) = -k := by ring
    rw [hk] at hn₁ hn₂
    rw [abs_le] at hn₁ hn₂
    rw [abs_le, add_mul]
    refine ⟨?_, ?_⟩
    · linarith [hn₁.1, hn₂.2]
    · linarith [hn₁.2, hn₂.1]
  · intro h
    have hcong : Compactification.GovC EV (Compactification.govFamily EV a) b.1 :=
      Compactification.GovC.congr EV (Compactification.govFamily_spec EV a) h
    have hres := restrict_eq_of_gov hcong (Compactification.govFamily_spec EV b)
    rw [Phi_apply, Phi_apply, hres]

/-- **The growth governing isomorphism (Section 8.1 / 8.3).**  The ring `S/∼` of real
sequences governed by a tame family, modulo asymptotic equivalence, is isomorphic to
`C(βℕ ∖ ℤ⁺, ℚ((t)))`.  This is the paper's isomorphism theorem for the Stone–Čech growth,
established through the ultrafilter-limit framework required when the naturals are isolated. -/
noncomputable def governingGrowthIso :
    (govSubringGrowth ⧸ RingHom.ker Phi) ≃+* C(Growth, ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective Phi_surjective

end GrowthCompactification
end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Corollary23
   ###################################################################### -/
section
open scoped BigOperators Topology
open Polynomial Filter

/-!
# Floor of `P(n) + small tail` is quasi-polynomial (Corollary 2.3)

Corollary 2.3 of the paper states: for `P ∈ ℚ[x]` and `0 ≠ Q ∈ tℚ[[t]]`, the function
`n ↦ ⌊P(n) + Q(1/n)⌋` is eventually a quasi-polynomial.  The analytic content is that the
"tail" `Q(1/n)` tends to `0` and is eventually of constant sign (its leading term
dominates), so the floor of `P(n) + Q(1/n)` eventually equals `⌊P(n)⌋` (or `⌊P(n)⌋ - 1`
on the residue classes where `P(n) ∈ ℤ`, in the negative-tail case), which is a
quasi-polynomial by Lemma 2.2 (`floor_isQuasiPoly`).

We abstract the tail `Q(1/n)` as an arbitrary real sequence `q` with `q n → 0`:

* `fract_poly_finite_range` : `n ↦ {P(n)}` has finite range (periodicity, Lemma 2.2).
* `one_sub_fract_poly_pos` : hence `1 - {P(n)} ≥ δ` for some `δ > 0` uniformly in `n`.
* `floor_add_small_eq` : if `q n → 0` and `q` is eventually `≥ 0`, then
  `⌊P(n) + q n⌋ = ⌊P(n)⌋` for all large `n`.
* `corollary_2_3` : consequently `n ↦ ⌊P(n) + q n⌋` is *eventually* a quasi-polynomial.
-/

namespace QPCF

/-
The fractional part `n ↦ {P(n)}` of a rational polynomial takes only finitely many
values (it is periodic, Lemma 2.2).
-/
theorem fract_poly_finite_range (P : Polynomial ℚ) :
    (Set.range (fun n : ℕ => Int.fract (P.eval (n : ℚ)))).Finite := by
  -- By `fract_poly_periodic P` there is a period `D > 0` with `Int.fract (P.eval (m:ℚ)) = Int.fract (P.eval (n:ℚ))` whenever `m ≡ n [MOD D]`.
  obtain ⟨D, hD_pos, hD_periodic⟩ : ∃ D : ℕ, 0 < D ∧ ∀ m n : ℕ, m % D = n % D → Int.fract (P.eval (m : ℚ)) = Int.fract (P.eval (n : ℚ)) := by
    have := fract_poly_periodic P; aesop;
  exact Set.Finite.subset ( Set.toFinite ( Finset.image ( fun n : ℕ => Int.fract ( P.eval ( n : ℚ ) ) ) ( Finset.range D ) ) ) ( by rintro x ⟨ m, rfl ⟩ ; exact Finset.mem_image.mpr ⟨ m % D, Finset.mem_range.mpr ( Nat.mod_lt _ hD_pos ), by simp [ hD_periodic m ( m % D ) ( by simp +decide ) ] ⟩ )

/-
There is `δ > 0` with `1 - {P(n)} ≥ δ` for all `n` (uniform gap below the next
integer), since `{P(n)}` has finite range in `[0,1)`.
-/
theorem one_sub_fract_poly_pos (P : Polynomial ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ, δ ≤ 1 - Int.fract (P.eval (n : ℚ)) := by
  -- The set `{1 - Int.fract (P.eval (n : ℚ)) | n : ℕ}` is finite since `Int.fract (P.eval (n : ℚ))` takes only finitely many values.
  have h_finite : Set.Finite {1 - Int.fract (P.eval (n : ℚ)) | n : ℕ} := by
    exact Set.Finite.subset ( Set.Finite.image ( fun x => 1 - x ) ( fract_poly_finite_range P ) ) fun x hx => by aesop;
  obtain ⟨δ, hδ⟩ : ∃ δ ∈ {1 - Int.fract (P.eval (n : ℚ)) | n : ℕ}, ∀ x ∈ {1 - Int.fract (P.eval (n : ℚ)) | n : ℕ}, δ ≤ x := by
    exact ⟨ Finset.min' ( h_finite.toFinset ) ⟨ _, h_finite.mem_toFinset.mpr ⟨ 0, rfl ⟩ ⟩, h_finite.mem_toFinset.mp ( Finset.min'_mem _ _ ), fun x hx => Finset.min'_le _ _ ( h_finite.mem_toFinset.mpr hx ) ⟩;
  exact ⟨ δ, by obtain ⟨ n, rfl ⟩ := hδ.1; exact sub_pos.mpr ( Int.fract_lt_one _ ), fun n => hδ.2 _ ⟨ n, rfl ⟩ ⟩

/-
**Corollary 2.3, analytic core (nonnegative tail).**  If the tail `q n → 0` and is
eventually nonnegative, then `⌊P(n) + q n⌋ = ⌊P(n)⌋` for all large `n`.
-/
theorem floor_add_small_eq (P : Polynomial ℚ) (q : ℕ → ℝ)
    (hq0 : Tendsto q atTop (𝓝 0)) (hqnn : ∀ᶠ n : ℕ in atTop, 0 ≤ q n) :
    ∀ᶠ n : ℕ in atTop, ⌊((P.eval (n : ℚ) : ℚ) : ℝ) + q n⌋ = ⌊P.eval (n : ℚ)⌋ := by
  obtain ⟨ δ, hδ_pos, hδ ⟩ := one_sub_fract_poly_pos P; have := hq0.eventually ( gt_mem_nhds <| show 0 < ( δ : ℝ ) by exact_mod_cast hδ_pos ) ; simp_all +decide [ Int.floor_eq_iff ] ;
  obtain ⟨ a, ha ⟩ := this; obtain ⟨ b, hb ⟩ := hqnn; use Max.max a b; intros n hn; specialize ha n ( le_trans ( le_max_left _ _ ) hn ) ; specialize hb n ( le_trans ( le_max_right _ _ ) hn ) ; constructor <;> norm_cast at *;
  · exact le_add_of_le_of_nonneg ( mod_cast Int.floor_le _ ) hb;
  · have := hδ n; rw [ Int.fract ] at this; norm_num at *; linarith [ ( by norm_cast : ( δ : ℝ ) ≤ 1 - ( P.eval ( n : ℚ ) - ⌊P.eval ( n : ℚ ) ⌋ ) ) ] ;

/-
There is `δ > 0` such that for every `n`, either `{P(n)} = 0` or `{P(n)} ≥ δ`
(the nonzero fractional parts are bounded away from `0`, since `{P(n)}` has finite
range).
-/
theorem fract_poly_pos_lb (P : Polynomial ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ,
      Int.fract (P.eval (n : ℚ)) = 0 ∨ δ ≤ Int.fract (P.eval (n : ℚ)) := by
  -- Consider the finite set `S = {Int.fract (P.eval (n:ℚ)) | n} \ {0}` of nonzero fractional-part values; it is finite (subset of the finite range from `fract_poly_finite_range P`) and every element is `> 0` (since `Int.fract ≥ 0` and it is `≠ 0`).
  set S := {x : ℚ | ∃ n : ℕ, Int.fract (P.eval (n : ℚ)) = x ∧ x ≠ 0} with hS_def
  have hS_finite : S.Finite := by
    exact Set.Finite.subset ( fract_poly_finite_range P ) fun x hx => by aesop;
  by_cases hS_empty : S.Nonempty;
  · obtain ⟨δ, hδ⟩ : ∃ δ ∈ S, ∀ x ∈ S, δ ≤ x := by
      exact ⟨ Finset.min' ( hS_finite.toFinset ) ( Finset.nonempty_of_ne_empty ( by aesop ) ), hS_finite.mem_toFinset.mp ( Finset.min'_mem _ _ ), fun x hx => Finset.min'_le _ _ ( hS_finite.mem_toFinset.mpr hx ) ⟩;
    exact ⟨ δ, by obtain ⟨ n, rfl, hn ⟩ := hδ.1; exact lt_of_le_of_ne ( Int.fract_nonneg _ ) ( Ne.symm hn ), fun n => Classical.or_iff_not_imp_left.2 fun hn' => hδ.2 _ ⟨ n, rfl, hn' ⟩ ⟩;
  · exact ⟨ 1, zero_lt_one, fun n => Or.inl <| Classical.not_not.1 fun hn => hS_empty ⟨ _, ⟨ n, rfl, hn ⟩ ⟩ ⟩

/-
**Corollary 2.3, analytic core (negative tail).**  If the tail `q n → 0` and is
eventually negative, then `⌊P(n) + q n⌋ = ⌊P(n)⌋` on residue classes where `P(n) ∉ ℤ`,
and `= ⌊P(n)⌋ - 1` where `P(n) ∈ ℤ`, for all large `n`.
-/
theorem floor_add_small_eq_neg (P : Polynomial ℚ) (q : ℕ → ℝ)
    (hq0 : Tendsto q atTop (𝓝 0)) (hqneg : ∀ᶠ n : ℕ in atTop, q n < 0) :
    ∀ᶠ n : ℕ in atTop, ⌊((P.eval (n : ℚ) : ℚ) : ℝ) + q n⌋ =
      ⌊P.eval (n : ℚ)⌋ - (if Int.fract (P.eval (n : ℚ)) = 0 then 1 else 0) := by
  -- Let `δ` be such that `0 < δ` and `∀ n, Int.fract (P.eval (n : ℚ)) = 0 ∨ δ ≤ Int.fract (P.eval (n : ℚ))`.
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ n : ℕ, Int.fract (P.eval (n : ℚ)) = 0 ∨ δ ≤ Int.fract (P.eval (n : ℚ)) := fract_poly_pos_lb P;
  filter_upwards [ hqneg, hq0.eventually ( Metric.ball_mem_nhds _ <| show ( 0 : ℝ ) < δ by exact_mod_cast hδ_pos ), hq0.eventually ( Metric.ball_mem_nhds _ <| show ( 0 : ℝ ) < 1 by norm_num ) ] with n hn hn' hn'';
  cases hδ n <;> simp_all +decide [ Int.floor_eq_iff ];
  · rw [ Int.fract_eq_iff ] at * ; norm_num at *;
    rcases ‹∃ z : ℤ, eval ( n : ℚ ) P = z› with ⟨ z, hz ⟩ ; norm_num [ hz ] ; constructor <;> linarith [ abs_lt.mp hn', abs_lt.mp hn'' ];
  · rw [ if_neg ];
    · constructor <;> norm_cast at *;
      · linarith [ abs_lt.mp hn', abs_lt.mp hn'', show ( ⌊eval ( n : ℚ ) P⌋ : ℝ ) + δ ≤ eval ( n : ℚ ) P from by exact_mod_cast by linarith [ Int.fract_add_floor ( eval ( n : ℚ ) P ) ] ];
      · norm_num;
        linarith [ show ( ⌊eval ( n : ℚ ) P⌋ : ℝ ) ≥ eval ( n : ℚ ) P - 1 by exact_mod_cast Int.sub_one_lt_floor _ |> le_of_lt, abs_lt.mp hn'' ];
    · linarith [ show ( δ : ℚ ) > 0 by positivity ]

/-
The quasi-polynomial `n ↦ ⌊P(n)⌋ - [P(n) ∈ ℤ]` (the negative-tail floor pattern) is
indeed a quasi-polynomial: on each residue class the indicator `[P(n) ∈ ℤ]` is constant
(since `{P(n)}` is periodic), so subtracting it keeps the quasi-polynomial form.
-/
theorem isQuasiPoly_floor_sub_indicator (P : Polynomial ℚ) :
    IsQuasiPoly (fun n => ⌊P.eval (n : ℚ)⌋ -
      (if Int.fract (P.eval (n : ℚ)) = 0 then 1 else 0)) := by
  -- By `floor_isQuasiPoly P` there is a period `D₁ > 0` and `g₁ : ZMod D₁ → ℚ[X]` with `(⌊P.eval (n:ℚ)⌋ : ℚ) = (g₁ (n:ZMod D₁)).eval (n:ℚ)` for all `n`.
  obtain ⟨D₁, hD₁⟩ := floor_isQuasiPoly P;
  -- By `fract_poly_periodic P` there is a period `D₂ > 0` such that `Int.fract (P.eval (m:ℚ)) = Int.fract (P.eval (n:ℚ))` whenever `m ≡ n [MOD D₂]`.
  obtain ⟨D₂, hD₂⟩ := fract_poly_periodic P;
  refine' ⟨ D₁ * D₂, mul_pos hD₁.1 hD₂.1, _ ⟩;
  obtain ⟨g₁, hg₁⟩ := hD₁.2
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ZMod (D₁ * D₂) → ℚ, ∀ n : ℕ, (if Int.fract (P.eval (n : ℚ)) = 0 then 1 else 0 : ℚ) = g₂ (n : ZMod (D₁ * D₂)) := by
    use fun r => if Int.fract (P.eval (r.val : ℚ)) = 0 then 1 else 0;
    intro n; specialize hD₂; have := hD₂.2 n ( n % ( D₁ * D₂ ) ) ; simp_all +decide [ Nat.ModEq ] ;
  use fun r => g₁ (r.val : ZMod D₁) - Polynomial.C (g₂ r);
  simp_all +decide;
  intro n; rw [ ← Nat.mod_add_div n ( D₁ * D₂ ) ] ; simp +decide ;

/-- **Corollary 2.3 (general, negative tail).**  For `P ∈ ℚ[x]` and a tail `q n → 0`
eventually negative, `n ↦ ⌊P(n) + q n⌋` is *eventually* a quasi-polynomial. -/
theorem corollary_2_3_neg (P : Polynomial ℚ) (q : ℕ → ℝ)
    (hq0 : Tendsto q atTop (𝓝 0)) (hqneg : ∀ᶠ n : ℕ in atTop, q n < 0) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
      ∀ᶠ n : ℕ in atTop, ⌊((P.eval (n : ℚ) : ℚ) : ℝ) + q n⌋ = g n := by
  refine ⟨fun n => ⌊P.eval (n : ℚ)⌋ -
    (if Int.fract (P.eval (n : ℚ)) = 0 then 1 else 0),
    isQuasiPoly_floor_sub_indicator P, ?_⟩
  filter_upwards [floor_add_small_eq_neg P q hq0 hqneg] with n hn using hn

/-- **Corollary 2.3.**  For `P ∈ ℚ[x]` and a tail `q n → 0` eventually nonnegative, the
sequence `n ↦ ⌊P(n) + q n⌋` is *eventually* a quasi-polynomial: it agrees, for all large
`n`, with the quasi-polynomial `n ↦ ⌊P(n)⌋`. -/
theorem corollary_2_3 (P : Polynomial ℚ) (q : ℕ → ℝ)
    (hq0 : Tendsto q atTop (𝓝 0)) (hqnn : ∀ᶠ n : ℕ in atTop, 0 ≤ q n) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
      ∀ᶠ n : ℕ in atTop, ⌊((P.eval (n : ℚ) : ℚ) : ℝ) + q n⌋ = g n := by
  refine ⟨fun n => ⌊P.eval (n : ℚ)⌋, floor_isQuasiPoly P, ?_⟩
  filter_upwards [floor_add_small_eq P q hq0 hqnn] with n hn using hn

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.Section8BooleanAlgebra
   ###################################################################### -/
section
/-!
# Section 8.3: a concrete governing Boolean algebra

The paper's §8.3 defines a **governing structure** on `ℤ⁺` to be a Boolean algebra `B` of
subsets satisfying

* (i)  every residue class belongs to `B`;
* (ii) `B` contains all cofinite sets;
* (iii) `B` is closed under finite intersections.

(A Boolean algebra is automatically closed under finite intersections, so (iii) is implied
by the Boolean-algebra structure together with (i)–(ii).)  The abstract growth framework of
`Section8Growth.lean` applies to the Stone space `γℕ(B) ∖ ℤ⁺` of any such `B`.  The remaining
gap flagged in `REMAINING_TO_VERIFY.md` is to exhibit **one concrete** such `B`.

This file constructs the smallest governing Boolean algebra: the algebra of **eventually
periodic** subsets of `ℕ` (equivalently, the Boolean algebra generated by all residue
classes together with all finite sets).  We:

* build it as a `BooleanSubalgebra (Set ℕ)` (`evPeriodicSubalgebra`), so all Boolean-algebra
  closure properties hold definitionally;
* verify the two governing axioms (residue classes and cofinite sets are members);
* package these as `IsGoverningStructure` and prove the concrete algebra satisfies it;
* show the algebra is **proper** (the set of perfect squares is not eventually periodic),
  so its Stone space lies strictly below `βℕ`, i.e. `γℕ(B) ∖ ℤ⁺` is a genuine intermediate
  compactification of the §8.2 hierarchy.
-/

namespace QPCF

open Set

/-- A subset `s ⊆ ℕ` is **eventually periodic** if, past some threshold `N`, membership is
invariant under shifting by a fixed positive period `d`. -/
def IsEvPeriodic (s : Set ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n ∈ s ↔ (n + d) ∈ s)

/-
Eventual periodicity with period `d` upgrades to any multiple `k * d`.
-/
theorem isEvPeriodic_multiple {s : Set ℕ} {d N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → (n ∈ s ↔ (n + d) ∈ s)) (k : ℕ) :
    ∀ n : ℕ, N ≤ n → (n ∈ s ↔ (n + k * d) ∈ s) := by
  induction k <;> simp_all +singlePass [ Nat.succ_mul, ← add_assoc ];
  grind

/-
The empty set is eventually periodic.
-/
theorem isEvPeriodic_empty : IsEvPeriodic (∅ : Set ℕ) := by
  exact ⟨ 1, by norm_num, 0, by norm_num ⟩

/-
Complements of eventually periodic sets are eventually periodic.
-/
theorem isEvPeriodic_compl {s : Set ℕ} (hs : IsEvPeriodic s) : IsEvPeriodic sᶜ := by
  rcases hs with ⟨ d, hd, N, hN ⟩ ; exact ⟨ d, hd, N, fun n hn => by simp +decide [ hN n hn ] ⟩ ;

/-
Intersections of eventually periodic sets are eventually periodic.
-/
theorem isEvPeriodic_inter {s t : Set ℕ} (hs : IsEvPeriodic s) (ht : IsEvPeriodic t) :
    IsEvPeriodic (s ∩ t) := by
  rcases hs with ⟨ d₁, hd₁, N₁, hN₁ ⟩ ; rcases ht with ⟨ d₂, hd₂, N₂, hN₂ ⟩ ; use d₁ * d₂; simp_all +decide [ mul_comm ] ;
  refine' ⟨ Nat.mul_pos hd₁ hd₂, Max.max N₁ N₂, fun n hn => _ ⟩;
  convert isEvPeriodic_multiple hN₁ d₂ n ( le_trans ( le_max_left _ _ ) hn ) |> fun h => h.and ( isEvPeriodic_multiple hN₂ d₁ n ( le_trans ( le_max_right _ _ ) hn ) ) using 1 ; ring

/-
Unions of eventually periodic sets are eventually periodic.
-/
theorem isEvPeriodic_union {s t : Set ℕ} (hs : IsEvPeriodic s) (ht : IsEvPeriodic t) :
    IsEvPeriodic (s ∪ t) := by
  convert isEvPeriodic_compl ( isEvPeriodic_inter ( isEvPeriodic_compl hs ) ( isEvPeriodic_compl ht ) ) using 1;
  grind +qlia

/-
Every residue class `{n | n % d = r}` (with `d ≥ 1`) is eventually periodic.
-/
theorem isEvPeriodic_residue (d r : ℕ) (hd : 1 ≤ d) :
    IsEvPeriodic {n : ℕ | n % d = r} := by
  exact ⟨ d, hd, 0, fun n hn => by simp +decide [ Nat.add_mod, Nat.mod_eq_of_lt hd ] ⟩

/-
Every cofinite set is eventually periodic (period `1`).
-/
theorem isEvPeriodic_cofinite {s : Set ℕ} (hs : sᶜ.Finite) : IsEvPeriodic s := by
  -- Since $s$ is cofinite, there exists some $N$ such that for all $n \geq N$, $n \in s$.
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, n ∈ s := by
    exact ⟨ hs.bddAbove.some + 1, fun n hn => Classical.not_not.1 fun hnn => not_lt_of_ge ( hs.bddAbove.choose_spec hnn ) hn ⟩;
  exact ⟨ 1, by norm_num, N, fun n hn => iff_of_true ( hN n hn ) ( hN ( n + 1 ) ( by linarith ) ) ⟩

/-- **The eventually-periodic sets form a Boolean subalgebra of `Set ℕ`.** -/
def evPeriodicSubalgebra : BooleanSubalgebra (Set ℕ) where
  carrier := {s | IsEvPeriodic s}
  supClosed' := fun _ hs _ ht => isEvPeriodic_union hs ht
  infClosed' := fun _ hs _ ht => isEvPeriodic_inter hs ht
  compl_mem' := fun hs => isEvPeriodic_compl hs
  bot_mem' := isEvPeriodic_empty

@[simp] theorem mem_evPeriodicSubalgebra {s : Set ℕ} :
    s ∈ evPeriodicSubalgebra ↔ IsEvPeriodic s := Iff.rfl

/-- **Governing axiom (i):** every residue class is a member. -/
theorem residue_mem_evPeriodicSubalgebra (d r : ℕ) (hd : 1 ≤ d) :
    {n : ℕ | n % d = r} ∈ evPeriodicSubalgebra :=
  isEvPeriodic_residue d r hd

/-- **Governing axiom (ii):** every cofinite set is a member. -/
theorem cofinite_mem_evPeriodicSubalgebra {s : Set ℕ} (hs : sᶜ.Finite) :
    s ∈ evPeriodicSubalgebra :=
  isEvPeriodic_cofinite hs

/-- The paper's §8.3 axioms for a governing structure, as a predicate on a family `B` of
subsets of `ℕ`. -/
structure IsGoverningStructure (B : Set (Set ℕ)) : Prop where
  empty_mem : ∅ ∈ B
  compl_mem : ∀ s ∈ B, sᶜ ∈ B
  union_mem : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ B
  inter_mem : ∀ s ∈ B, ∀ t ∈ B, s ∩ t ∈ B
  residue_mem : ∀ d r : ℕ, 1 ≤ d → {n : ℕ | n % d = r} ∈ B
  cofinite_mem : ∀ s : Set ℕ, sᶜ.Finite → s ∈ B

/-- **The eventually-periodic algebra is a governing structure (§8.3).** -/
theorem isGoverningStructure_evPeriodic :
    IsGoverningStructure {s : Set ℕ | IsEvPeriodic s} where
  empty_mem := isEvPeriodic_empty
  compl_mem := fun _ hs => isEvPeriodic_compl hs
  union_mem := fun _ hs _ ht => isEvPeriodic_union hs ht
  inter_mem := fun _ hs _ ht => isEvPeriodic_inter hs ht
  residue_mem := fun d r hd => isEvPeriodic_residue d r hd
  cofinite_mem := fun _ hs => isEvPeriodic_cofinite hs

/-
The set of perfect squares is **not** eventually periodic.
-/
theorem not_isEvPeriodic_squares : ¬ IsEvPeriodic {n : ℕ | ∃ m, n = m ^ 2} := by
  rintro ⟨ d, hd, N, h ⟩;
  -- Choose $m$ such that $m \geq N$ and $m \geq d$, hence $m \geq 1$ and $m^2 \geq m \geq N$.
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : ℕ, N ≤ m ∧ d ≤ m ∧ 1 ≤ m := by
    exact ⟨ N + d, by linarith, by linarith, by linarith ⟩;
  obtain ⟨ k, hk ⟩ := h ( m^2 ) ( by nlinarith ) |>.1 ⟨ m, rfl ⟩;
  nlinarith [ show k > m by nlinarith ]

/-
**The governing algebra is proper:** it is not all of `Set ℕ` (the squares are excluded).
Hence its Stone space lies strictly below `βℕ`, giving a genuine intermediate
compactification `γℕ(B) ∖ ℤ⁺` in the sense of §8.2/§8.3.
-/
theorem evPeriodicSubalgebra_ne_top : evPeriodicSubalgebra ≠ ⊤ := by
  -- By contradiction, assume that `evPeriodicSubalgebra` is equal to `⊤`.
  by_contra h_contra;
  have h_squares : {n : ℕ | ∃ m, n = m^2} ∈ evPeriodicSubalgebra := by
    aesop;
  exact not_isEvPeriodic_squares <| by rwa [ mem_evPeriodicSubalgebra ] at h_squares;

end QPCF
end



/- ######################################################################
   ##  RequestProject.QPCF.GaussExamples
   ###################################################################### -/
section
open Polynomial

/-!
# Concrete Gauss structures (Section 9.3)

This file instantiates the abstract `GaussStructure` framework of
`RequestProject.QPCF.GaussStructure` on two of the concrete rings from the paper's list
of examples (Section 9.3):

* **Example 9.4 (Formal Laurent series).**  `laurentGauss` : the Gauss structure on
  `Q((t)) = LaurentSeries ℚ` whose integer subring is `Q[t⁻¹]` (Laurent series supported
  on nonpositive exponents) and whose floor is the *polynomial part* — the truncation
  keeping the coefficients of exponent `≤ 0`.  This is the formal Gauss map of Section 2.

* **Example 9.8 (Rational function field).**  `ratFuncGauss` : the Gauss structure on
  `Q(t) = RatFunc ℚ` whose integer subring is `Q[t]` (the image of the polynomials) and
  whose floor is the *polynomial part under Euclidean division* `num / denom`.

Both instantiate the classical template `(R, O, ⌊·⌋, G)` with `G x = {x}⁻¹` derived from
the abstract framework.
-/

namespace QPCF

open HahnSeries

/-! ### Example 9.4 — formal Laurent series `Q((t))` -/

/-- A Laurent series is a *polynomial in `t⁻¹`* (an element of `Q[t⁻¹]`) exactly when all
its coefficients at positive exponents vanish.  Because the support of a Laurent series is
partially well-ordered (bounded below), this is equivalent to having finite support inside
the nonpositive exponents, i.e. being a genuine polynomial in `t⁻¹`. -/
def IsPolyPart (f : LaurentSeries ℚ) : Prop := ∀ i : ℤ, 0 < i → f.coeff i = 0

theorem isPolyPart_zero : IsPolyPart (0 : LaurentSeries ℚ) := by
  exact fun i hi => by simp +decide [ HahnSeries.coeff_zero ] ;

theorem isPolyPart_one : IsPolyPart (1 : LaurentSeries ℚ) := by
  intro i hi; by_cases hi' : i = 0 <;> simp_all +decide

theorem isPolyPart_add {f g : LaurentSeries ℚ} (hf : IsPolyPart f) (hg : IsPolyPart g) :
    IsPolyPart (f + g) := by
  intro i hi; simp +decide [ hf i hi, hg i hi ] ;

theorem isPolyPart_neg {f : LaurentSeries ℚ} (hf : IsPolyPart f) : IsPolyPart (-f) := by
  intro i hi; simp +decide [ hf i hi ] ;

theorem isPolyPart_mul {f g : LaurentSeries ℚ} (hf : IsPolyPart f) (hg : IsPolyPart g) :
    IsPolyPart (f * g) := by
  intro i hi;
  rw [ HahnSeries.coeff_mul, Finset.sum_eq_zero ];
  simp_all +decide [ Finset.mem_addAntidiagonal ];
  intro a b ha hb hab; have := hf a; have := hg b; simp_all +decide [ IsPolyPart ] ;
  grind +qlia

/-- The integer subring `Q[t⁻¹]` of `Q((t))`. -/
def laurentIntSubring : Subring (LaurentSeries ℚ) where
  carrier := {f | IsPolyPart f}
  zero_mem' := isPolyPart_zero
  one_mem' := isPolyPart_one
  add_mem' := isPolyPart_add
  neg_mem' := isPolyPart_neg
  mul_mem' := isPolyPart_mul

/-- The formal floor on `Q((t))`: the polynomial part, i.e. the truncation keeping the
coefficients of nonpositive exponent (`i < 1`). -/
noncomputable def laurentFloor (f : LaurentSeries ℚ) : LaurentSeries ℚ :=
  HahnSeries.truncLT (1 : ℤ) f

theorem laurentFloor_mem (f : LaurentSeries ℚ) : IsPolyPart (laurentFloor f) := by
  -- The truncation of a Laurent series at 1 removes all terms with positive exponents, leaving only the constant term and terms with negative exponents. Therefore, the polynomial part of the truncated series is zero.
  intros i hi
  simp [laurentFloor, HahnSeries.coeff_truncLT]
  grind +qlia

theorem laurentFloor_eq_self (f : LaurentSeries ℚ) (hf : IsPolyPart f) :
    laurentFloor f = f := by
  -- By definition of `laurentFloor`, we have `laurentFloor f = HahnSeries.truncLT 1 f`.
  ext i
  simp [laurentFloor];
  exact fun hi => Eq.symm ( hf i ( by linarith ) )

/-- **Example 9.4 (Formal Laurent series).**  The Gauss structure
`(Q((t)), Q[t⁻¹], polynomial part, G)`. -/
noncomputable def laurentGauss : GaussStructure (LaurentSeries ℚ) where
  O := laurentIntSubring
  floor := laurentFloor
  floor_mem := laurentFloor_mem
  floor_eq_self := laurentFloor_eq_self

/-! ### Example 9.8 — rational function field `Q(t)` -/

/-- The integer subring `Q[t]` of `Q(t)`: the image of the polynomials. -/
noncomputable def ratFuncIntSubring : Subring (RatFunc ℚ) :=
  (algebraMap ℚ[X] (RatFunc ℚ)).range

/-- The floor on `Q(t)`: the polynomial part of `f = num/denom` under Euclidean
division, `⌊f⌋ = num / denom` (polynomial division quotient), viewed back in `Q(t)`. -/
noncomputable def ratFuncFloor (f : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (f.num / f.denom)

theorem ratFuncFloor_mem (f : RatFunc ℚ) : ratFuncFloor f ∈ ratFuncIntSubring := by
  exact ⟨ _, rfl ⟩

theorem ratFuncFloor_eq_self (f : RatFunc ℚ) (hf : f ∈ ratFuncIntSubring) :
    ratFuncFloor f = f := by
  -- Since $f$ is in the range of the polynomial algebra map, there exists some polynomial $p$ such that $f = \text{algebraMap}(p)$.
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℚ, f = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
    exact hf.imp fun p hp => hp.symm;
  convert RatFunc.num_algebraMap p using 1;
  constructor <;> intro h <;> simp_all +decide [ ratFuncFloor ]

/-- **Example 9.8 (Rational function field).**  The Gauss structure
`(Q(t), Q[t], polynomial part, G)` recovering the continued fraction expansion of
rational functions via the Euclidean algorithm. -/
noncomputable def ratFuncGauss : GaussStructure (RatFunc ℚ) where
  O := ratFuncIntSubring
  floor := ratFuncFloor
  floor_mem := ratFuncFloor_mem
  floor_eq_self := ratFuncFloor_eq_self

end QPCF
end



/- ######################################################################
   ##  Capstone: paper cross-reference (from QPCF_All.lean)
   ###################################################################### -/
section
/-
# `QPCF_All.lean` — the whole paper, in one place

This is the single, all-encompassing capstone of the formalization of

  *On some rings of continued fractions with asymptotically polynomial
   partial quotients*  (`qpcf_article-6.pdf`; corrected source `qpcf_revised.tex`).

Reading this file top to bottom mirrors the paper: for **every** numbered
definition, lemma, proposition, theorem, corollary and worked example we record
the corresponding machine-checked Lean declaration under a `paper_*` name whose
number matches the (revised) paper.  The actual proofs live in the modular
development under `RequestProject/QPCF/`, imported transitively via
`RequestProject.Main`; here they are only re-exported and catalogued.

The `paper_*` names are therefore a proof-checked table of contents: each entry
compiles **iff** the cited declaration exists with the cited statement, so this
file is itself a verification that the paper↔Lean cross-reference
(Appendix B of `qpcf_revised.tex`) is accurate.

Soundness.  Every re-exported result depends only on the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (see `#print axioms` at the end).
Items flagged `†` in `qpcf_revised.tex` / `REMAINS_TO_VERIFY.md` carry an
explicit `L`-specific analytic hypothesis; that is visible in their Lean type.

Corrections applied in `qpcf_revised.tex` and reflected here:
* Example 1.1 / 3.9 — corrected Euler–Maclaurin coefficients
  (`realPQ_one_RTail`, `realPQ_two_RTail`);
* Lemma 6.2 — the false "product of two irrationals is irrational" is replaced by
  the exact rationality criterion `mul_isRat_iff` (its true form) and the one-sided
  cancellation `isRat_of_mul_right` (with the counterexample
  `not_irrational_product_irrational` recorded);
* Theorem 7.1 — the proof is carried through the ordered floor
  (`collective_unboundedness_ratPow_corrected`), with the unconditional instance
  `collective_unboundedness_half` for `α = ±1/2`.
-/

namespace QPCF.Paper

/-! ## Section 2 — The formal Gauss map on Laurent series -/

/-- Definition 2.1 (quasi-polynomial). -/
abbrev paper_def_2_1 := @QPCF.IsQuasiPoly
/-- Lemma 2.2 (floor of a rational polynomial is a quasi-polynomial). -/
alias paper_lem_2_2 := QPCF.floor_isQuasiPoly
/-- Corollary 2.3 (floor of `P(n) + Q(1/n)`), nonnegative-tail case. -/
alias paper_cor_2_3 := QPCF.corollary_2_3
/-- Corollary 2.3, negative-tail case (the sign correction). -/
alias paper_cor_2_3_neg := QPCF.corollary_2_3_neg
/-- Definition 2.4 (formal floor / fractional part / Gauss map): the `t`-ordered
floor `ofloorG` and its Gauss map `ogaussG`, and the formal Gauss iterate. -/
noncomputable abbrev paper_def_2_4_floor := @QPCF.ofloorG
noncomputable abbrev paper_def_2_4_gauss := @QPCF.ogaussG
noncomputable abbrev paper_def_2_4_gaussIter := @QPCF.gaussIter
/-- Construction 2.5 (formal continued fraction): formal partial quotients,
termination, and termination `↔` rationality. -/
noncomputable abbrev paper_constr_2_5_pq := @QPCF.formalPartialQuotient
abbrev paper_constr_2_5_terminates := @QPCF.Terminates
alias paper_constr_2_5_iff := QPCF.terminates_iff_isRat_uncond
/-- Example 2.6 (= 1.1): the `ζ(3)` tail `R_N`, `PQ₁ = 2N²+2N`, `PQ₂ = 1`. -/
alias paper_ex_2_6_pq1 := QPCF.realPQ_one_RTail
alias paper_ex_2_6_pq2 := QPCF.realPQ_two_RTail
/-- Example 2.7 (= 1.2): `cos(1/n)`, `PQ₂ = 2n²−1`. -/
alias paper_ex_2_7_pq2 := QPCF.realPQ_two_cos_eq

/-! ## Section 3 — Sequences and the governing family map -/

/-- Definition 3.1 (Poincaré governance), and the Poincaré value `pval`. -/
abbrev paper_def_3_1 := @QPCF.Governs
noncomputable abbrev paper_def_3_1_pval := @QPCF.pval
/-- Definition 3.2, case (A) — **forward direction**, per adapted residue class:
a governed irrational sequence's depth-`m` partial quotient equals a genuine per-class
polynomial (corrected Definition 3.2, with the degree-growth clause (C)). -/
alias paper_def_3_2_forward := QPCF.realPQ_corrected_def_3_2_forward
/-- Definition 3.2, case (A) — **forward direction, all residues, single modulus**:
for a governed irrational sequence, at each fixed depth `m` the integer partial-quotient
function `n ↦ ⌊realPQ m (a n)⌋` is eventually equal to a genuine quasi-polynomial (one
modulus covering every residue). -/
alias paper_def_3_2_forward_allResidues := QPCF.realPQ_floor_isQuasiPoly_of_governs
/-- Definition 3.2, case (A) — **canonical forward statement, all residues**: for a
governed irrational sequence, at every depth and on every residue class the depth-`m`
partial quotient is eventually *exactly* a genuine per-class polynomial `p m r ∈ ℚ[X]`,
each integer-valued on its class, with the degree-growth clause (C) along every coherent
thread.  This merges the exactness/integrality/(C) of `paper_def_3_2_forward` with the
all-residues coverage of `paper_def_3_2_forward_allResidues`. -/
alias paper_def_3_2_forward_canonical := QPCF.realPQ_forward_corrected_allResidues
/-- Lemma 3.3 (floor stability). -/
alias paper_lem_3_3 := QPCF.floor_stability
/-- Lemma 3.4 (inversion stability). -/
alias paper_lem_3_4 := QPCF.inversion_stability
/-- Proposition 3.5 (bounded degree ⇒ rationality; full `Terminates ↔ IsRat`). -/
alias paper_prop_3_5 := QPCF.terminates_iff_isRat_uncond
alias paper_prop_3_5_ratTerm := QPCF.isRat_terminates_uncond
/-- Theorem 3.6(i) (formal stability); and its discharge from a positive
leading-coefficient (non-degeneracy) hypothesis `†`. -/
alias paper_thm_3_6_i := QPCF.full_stability_i
alias paper_thm_3_6_i_posLead := QPCF.full_stability_i_of_pos_leading
/-- Theorem 3.6(ii) (convergent-error identity). -/
alias paper_thm_3_6_ii := QPCF.formal_cont_value
alias paper_thm_3_6_ii_real := QPCF.cont_value
/-- Proposition 3.7 (existence & uniqueness of the governing family). -/
alias paper_prop_3_7_exists := QPCF.Governs.exists
alias paper_prop_3_7_unique := QPCF.Governs.unique
/-- Definition 3.8 (the governing family map `Φ`). -/
noncomputable abbrev paper_def_3_8 := @QPCF.govGenPhi

/-! ## Section 4 — The two rings and the isomorphism theorem -/

/-- Definition 4.2 (asymptotic equivalence `∼`). -/
abbrev paper_def_4_2 := @QPCF.AsymEquiv
/-- Lemma 4.3 (`∼` is a congruence). -/
alias paper_lem_4_3_add := QPCF.asymEquiv_add
alias paper_lem_4_3_mul := QPCF.asymEquiv_mul
/-- Theorem 4.4 (= 1.3, main theorem): `S/∼ ≅ C(Ẑ, ℚ((t)))`. -/
noncomputable abbrev paper_thm_4_4 := @QPCF.theorem_4_4
noncomputable abbrev paper_thm_4_4_iso := @QPCF.governingGenIso

/-! ## Section 5 — Degree growth and compactness -/

/-- Lemma 5.1 (rational-constant exhaustion). -/
alias paper_lem_5_1 := QPCF.lemma_5_1
alias paper_lem_5_1_posDeg := QPCF.lemma_5_1_positive_degree
/-- Lemma 5.2 (pointwise degree growth): infinitely many positive-degree depths. -/
alias paper_lem_5_2 := QPCF.lemma_5_2
alias paper_lem_5_2_infinite := QPCF.edeg_infinitely_pos
/-- Lemma 5.3 (uniform degree growth over a compact space) `†`. -/
alias paper_lem_5_3 := QPCF.lemma_5_3
alias paper_lem_5_3_core := QPCF.uniform_of_pointwise
/-- Corollary 5.4 (uniform min-degree growth) `†`. -/
alias paper_cor_5_4 := QPCF.corollary_5_4

/-! ## Section 6 — Proof of the isomorphism theorem -/

/-- Proposition 6.1 (homomorphism): governance of sums/products. -/
alias paper_prop_6_1_add := QPCF.Governs.add
alias paper_prop_6_1_mul := QPCF.Governs.mul
/-- Lemma 6.2 (Laurent multiplication), corrected form: valuation additivity, the exact
rationality criterion `mul_isRat_iff` (the true form of the paper's false biconditional),
its one-sided cancellation special cases, and the counterexample to the paper's
over-strong printed claim. -/
alias paper_lem_6_2_order := QPCF.order_mul_eq
alias paper_lem_6_2_criterion := QPCF.mul_isRat_iff
alias paper_lem_6_2_cancel_right := QPCF.isRat_of_mul_right
alias paper_lem_6_2_cancel_left := QPCF.isRat_of_mul_left
alias paper_lem_6_2_counterexample := QPCF.not_irrational_product_irrational
/-- Lemma 6.3 (sufficient precision) `†`. -/
alias paper_lem_6_3 := QPCF.lemma_6_3
/-- Theorem 6.4 (closure and realization) `†`. -/
alias paper_thm_6_4_add := QPCF.theorem_6_4_add
alias paper_thm_6_4_mul := QPCF.theorem_6_4_mul
/-- Lemma 6.5 (gluing quasi-polynomials to a global expansion). -/
alias paper_lem_6_5 := QPCF.lemma_6_5
alias paper_lem_6_5_borel := QPCF.lemma_6_5_borel

/-! ## Section 7 — Application: collective unboundedness -/

/-- Theorem 7.1 (= 1.4), general form from the stability hypothesis `†`. -/
alias paper_thm_7_1 := QPCF.theorem_7_1
/-- Theorem 7.1 for `((n+1)/n)^α`, corrected (ordered-floor) route `†`. -/
alias paper_thm_7_1_ratPow := QPCF.collective_unboundedness_ratPow_corrected
/-- The satisfiable general transfer underlying it. -/
alias paper_thm_7_1_transfer := QPCF.collective_unboundedness_of_tendsto
/-- The hint-free reduction of Theorem 7.1 for `(1+t)^α` to two real-CF inputs. -/
alias paper_thm_7_1_reduction := QPCF.hstab_ratPow_of_realCF
/-- Theorem 7.1 **unconditional** for `α = 1/2` and `α = -1/2`. -/
alias paper_thm_7_1_half := QPCF.collective_unboundedness_half
alias paper_thm_7_1_neghalf := QPCF.collective_unboundedness_neghalf
/-- Theorem 7.1 (= 1.4) **fully unconditional** for every non-integer rational `α`, via the
per-residue branch Gauss tower (`RequestProject.QPCF.PerResidueStability`). -/
alias paper_thm_7_1_unconditional := QPCF.collective_unboundedness_ratPow_unconditional
/-- General-sequence unconditional form: for any `a` governed by an irrational `L`. -/
alias paper_thm_7_1_governs_unconditional := QPCF.collective_unboundedness_of_governs
/-- Companion: `(1+t)^α` is irrational and governs `((n+1)/n)^α`. -/
alias paper_thm_7_1_governed := QPCF.ratPow_irrational_and_governed'

/-! ## Section 8 — Generalizations -/

/-- §8 abstract: `S/∼ ≅ C(Y, ℚ((t)))` for any clustering compactification `†`. -/
noncomputable abbrev paper_sec8_abstract := @QPCF.Compactification.governingCompactIso
/-- §8 profinite instance (`Ẑ`). -/
noncomputable abbrev paper_sec8_profinite := @QPCF.Compactification.governingProfiniteIso
/-- §8.2 Beatty / compact-group instance on `AddCircle 1`. -/
noncomputable abbrev paper_sec8_beatty := @QPCF.Compactification.governingBeattyIso
alias paper_sec8_beatty_clustering := QPCF.Compactification.clustering_beatty
/-- §8.1/8.3 Stone–Čech growth `βℕ∖ℤ⁺` instance. -/
noncomputable abbrev paper_sec8_growth := @QPCF.GrowthCompactification.governingGrowthIso
/-- §8.3 a concrete governing Boolean algebra (eventually-periodic sets), proper. -/
alias paper_sec8_boolean := QPCF.isGoverningStructure_evPeriodic
alias paper_sec8_boolean_proper := QPCF.evPeriodicSubalgebra_ne_top

/-! ## Section 9 — Gauss structures and functoriality -/

/-- Definition 9.1 (Gauss structure). -/
abbrev paper_def_9_1 := @QPCF.GaussStructure
/-- Definition 9.2 (morphisms; the category `Gauss`). -/
abbrev paper_def_9_2_hom := @QPCF.GaussHom
abbrev paper_def_9_2_iso := @QPCF.GaussIso
/-- Example 9.3 (real continued fractions). -/
noncomputable abbrev paper_ex_9_3 := @QPCF.realGauss
/-- Example 9.4 (formal Laurent series). -/
noncomputable abbrev paper_ex_9_4 := @QPCF.laurentGauss
/-- Example 9.5 (continuous functions over `Ẑ`). -/
noncomputable abbrev paper_ex_9_5 := @QPCF.czHatGaussProfinite
/-- Example 9.6 (the asymptotic sequence ring). -/
noncomputable abbrev paper_ex_9_6 := @QPCF.asymSeqGauss
/-- Example 9.7 (p-adic Laurent series). -/
noncomputable abbrev paper_ex_9_7 := @QPCF.padicLaurentGauss
/-- Example 9.8 (rational function field). -/
noncomputable abbrev paper_ex_9_8 := @QPCF.ratFuncGauss
/-- Theorem 9.9 (the main isomorphism is an isomorphism of Gauss structures). -/
noncomputable abbrev paper_thm_9_9 := @QPCF.governingGaussIso
alias paper_thm_9_9_ring := QPCF.governingGaussIso_toRingEquiv

end QPCF.Paper

/-! ## Axiom audit of the headline results -/
section AxiomAudit
open QPCF
-- Main isomorphism (Theorem 4.4 / 1.3) and collective unboundedness (Theorem 7.1).
#print axioms theorem_4_4
#print axioms theorem_7_1
#print axioms collective_unboundedness_half
#print axioms Compactification.governingCompactIso
-- Theorem 7.1 fully unconditional for every non-integer rational `α` (branch route).
#print axioms collective_unboundedness_ratPow_unconditional
#print axioms collective_unboundedness_of_governs
-- Definition 3.2 case (A) forward direction: per-class and all-residues (single modulus).
#print axioms realPQ_corrected_def_3_2_forward
#print axioms realPQ_floor_isQuasiPoly_of_governs
#print axioms realPQ_forward_corrected_allResidues
end AxiomAudit
end
