import Gamma.PartialQuotients

/-! # The ring `A_B` and the space of regimes

By `theorem_gamma`, the quotient ring `A_B = S(B) / flat` is isomorphic to
`C(X_B, ℚ((t)))`, where `X_B = gammaRemainder B`.  This file reads off ring-theoretic
properties of `C(X_B, ℚ((t)))` from the topology of `X_B`.

* Clopen sets of `X_B` are exactly the basic clopens `Ŝ` (`isClopen_eq_basicClopen`),
  and `Ŝ = T̂` exactly when `S` and `T` differ by a finite set
  (`basicClopen_eq_iff`).
* Idempotents are exactly the indicators `1_Ŝ` (`isIdempotentElem_iff`), with
  `1_Ŝ = 1_T̂` iff `S Δ T` is finite, `1_{S∩T} = 1_Ŝ 1_T̂` and `1_{Sᶜ} = 1 - 1_Ŝ`.
* Units are the nowhere-vanishing functions (`isUnit_iff`); there are zero divisors
  (`exists_zero_divisors`).
* Maximal ideals are exactly the kernels of evaluation at regimes
  (`isMaximal_iff_eq_evalIdeal`), and distinct regimes give distinct kernels.
* Two governing structures give isomorphic rings iff their spaces of regimes are
  homeomorphic (`nonempty_ringEquiv_iff`, `nonempty_quotientRingEquiv_iff`).
-/

namespace QPCF.Gamma

open Filter Topology
open scoped LaurentSeries BigOperators
open Classical

set_option autoImplicit false

/-- The Laurent-series field is a `T1` space (it is a valued field). -/
theorem laurent_t1 : T1Space ℚ⸨X⸩ := inferInstance

/-- A function defined by cases on a clopen set is continuous when each case is
continuous on its side. -/
theorem continuous_ite_clopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} (hW : IsClopen W) {g h : X → Y}
    (hg : ∀ x ∈ W, ContinuousAt g x) (hh : ∀ x ∉ W, ContinuousAt h x) :
    Continuous (fun x => if x ∈ W then g x else h x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ W
  · have heq : (fun y => if y ∈ W then g y else h y) =ᶠ[𝓝 x] g := by
      filter_upwards [hW.isOpen.mem_nhds hx] with y hy
      simp [hy]
    exact (hg x hx).congr heq.symm
  · have heq : (fun y => if y ∈ W then g y else h y) =ᶠ[𝓝 x] h := by
      filter_upwards [hW.compl.isOpen.mem_nhds hx] with y hy
      simp only [Set.mem_compl_iff] at hy
      simp [hy]
    exact (hh x hx).congr heq.symm

/-- `1 - ∏ (1 - gᵢ)` lies in an ideal containing every `gᵢ`. -/
theorem one_sub_prod_one_sub_mem {R : Type*} [CommRing R] (I : Ideal R) {ι : Type*}
    (t : Finset ι) (g : ι → R) (hg : ∀ i ∈ t, g i ∈ I) :
    1 - ∏ i ∈ t, (1 - g i) ∈ I := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h2 := hg a (Finset.mem_insert_self a s)
    have hid : 1 - (1 - g a) * ∏ i ∈ s, (1 - g i) =
        (1 - ∏ i ∈ s, (1 - g i)) + g a * ∏ i ∈ s, (1 - g i) := by ring
    rw [hid]
    exact I.add_mem h1 (I.mul_mem_right _ h2)

variable (B : GoverningStructure)

/-! ## Basic clopen sets -/

theorem basicClopen_empty : basicClopen B ⟨∅, empty_mem B⟩ = ∅ := by
  ext U
  simp only [basicClopen, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact U.1.empty_not_mem

theorem mem_union_iff (U : gammaRemainder B) (S T : BSet B) :
    U.1.Mem ⟨S.1 ∪ T.1, B.union_mem S.2 T.2⟩ ↔ U.1.Mem S ∨ U.1.Mem T := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have a := (U.1.compl_mem_iff_not_mem S).mpr h1
    have b := (U.1.compl_mem_iff_not_mem T).mpr h2
    have c := U.1.inter_mem (U.1.inter_mem a b) h
    apply U.1.empty_not_mem
    refine U.1.superset_mem ?_ c
    intro n hn
    rcases hn.2 with hs | ht
    · exact (hn.1.1 hs).elim
    · exact (hn.1.2 ht).elim
  · rintro (h | h)
    · exact U.1.superset_mem Set.subset_union_left h
    · exact U.1.superset_mem Set.subset_union_right h

theorem mem_inter_iff (U : gammaRemainder B) (S T : BSet B) :
    U.1.Mem ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ ↔ U.1.Mem S ∧ U.1.Mem T := by
  constructor
  · intro h
    exact ⟨U.1.superset_mem Set.inter_subset_left h,
      U.1.superset_mem Set.inter_subset_right h⟩
  · rintro ⟨h1, h2⟩
    exact U.1.inter_mem h1 h2

theorem basicClopen_union (S T : BSet B) :
    basicClopen B ⟨S.1 ∪ T.1, B.union_mem S.2 T.2⟩ =
      basicClopen B S ∪ basicClopen B T := by
  ext U
  exact mem_union_iff B U S T

theorem basicClopen_inter (S T : BSet B) :
    basicClopen B ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ =
      basicClopen B S ∩ basicClopen B T := by
  ext U
  exact mem_inter_iff B U S T

theorem basicClopen_compl (S : BSet B) :
    basicClopen B ⟨S.1ᶜ, B.compl_mem S.2⟩ = (basicClopen B S)ᶜ := by
  ext U
  exact U.1.compl_mem_iff_not_mem S

/-- Two distinct regimes are separated by a member of `B`. -/
theorem exists_separating {U V : gammaRemainder B} (h : U ≠ V) :
    ∃ S : BSet B, U.1.Mem S ∧ ¬ V.1.Mem S := by
  by_contra hc
  push_neg at hc
  apply h
  apply Subtype.ext
  apply GammaUltrafilter.ext
  intro S
  constructor
  · exact hc S
  · intro hV
    by_contra hU
    have h1 := hc _ ((U.1.compl_mem_iff_not_mem S).mpr hU)
    exact ((V.1.compl_mem_iff_not_mem S).mp h1) hV

/-- `Ŝ = T̂` exactly when `S` and `T` differ by a finite set. -/
theorem basicClopen_eq_iff (S T : BSet B) :
    basicClopen B S = basicClopen B T ↔ (symmDiff S.1 T.1).Finite := by
  constructor
  · intro heq
    by_contra hinf
    rw [Set.symmDiff_def] at hinf
    rcases Set.infinite_union.mp hinf with h | h
    · have hB : S.1 \ T.1 ∈ B := by
        rw [Set.diff_eq]; exact B.inter_mem S.2 (B.compl_mem T.2)
      obtain ⟨U, hU⟩ := exists_free_ultrafilter_containing B hB h
      have hUS : U ∈ basicClopen B S :=
        (U.1.superset_mem (T := S) Set.diff_subset hU : U.1.Mem S)
      have hUT : U ∈ basicClopen B T := by rw [← heq]; exact hUS
      have hc : U.1.Mem ⟨T.1ᶜ, B.compl_mem T.2⟩ :=
        U.1.superset_mem (S := ⟨S.1 \ T.1, hB⟩) (fun n (hn : n ∈ S.1 \ T.1) => hn.2) hU
      exact ((U.1.compl_mem_iff_not_mem T).mp hc) hUT
    · have hB : T.1 \ S.1 ∈ B := by
        rw [Set.diff_eq]; exact B.inter_mem T.2 (B.compl_mem S.2)
      obtain ⟨U, hU⟩ := exists_free_ultrafilter_containing B hB h
      have hUT : U ∈ basicClopen B T :=
        (U.1.superset_mem (T := T) Set.diff_subset hU : U.1.Mem T)
      have hUS : U ∈ basicClopen B S := by rw [heq]; exact hUT
      have hc : U.1.Mem ⟨S.1ᶜ, B.compl_mem S.2⟩ :=
        U.1.superset_mem (S := ⟨T.1 \ S.1, hB⟩) (fun n (hn : n ∈ T.1 \ S.1) => hn.2) hU
      exact ((U.1.compl_mem_iff_not_mem S).mp hc) hUS
  · intro hfin
    have hD : (symmDiff S.1 T.1)ᶜ ∈ B := cofinite_mem B (by rw [compl_compl]; exact hfin)
    have hDU : ∀ U : gammaRemainder B, U.1.Mem ⟨(symmDiff S.1 T.1)ᶜ, hD⟩ :=
      fun U => U.2 _ (by rw [compl_compl]; exact hfin)
    ext U
    constructor
    · intro hU
      show U.1.Mem T
      refine U.1.superset_mem ?_ (U.1.inter_mem hU (hDU U))
      intro n hn
      by_contra hT
      exact hn.2 (Set.mem_symmDiff.mpr (Or.inl ⟨hn.1, hT⟩))
    · intro hU
      show U.1.Mem S
      refine U.1.superset_mem ?_ (U.1.inter_mem hU (hDU U))
      intro n hn
      by_contra hS
      exact hn.2 (Set.mem_symmDiff.mpr (Or.inr ⟨hn.1, hS⟩))

/-- A finite union of basic clopens is a basic clopen. -/
theorem exists_basicClopen_biUnion {ι : Type*} (t : Finset ι) (S : ι → BSet B) :
    ∃ T : BSet B, basicClopen B T = ⋃ i ∈ t, basicClopen B (S i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨⟨∅, empty_mem B⟩, by rw [basicClopen_empty]; simp⟩
  | @insert a s ha ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨⟨(S a).1 ∪ T.1, B.union_mem (S a).2 T.2⟩, ?_⟩
    rw [basicClopen_union, hT, Finset.set_biUnion_insert]

/-- Every clopen set of regimes is a basic clopen `Ŝ`. -/
theorem isClopen_eq_basicClopen {C : Set (gammaRemainder B)} (hC : IsClopen C) :
    ∃ S : BSet B, C = basicClopen B S := by
  have hloc : ∀ x ∈ C, ∃ S : BSet B, x ∈ basicClopen B S ∧ basicClopen B S ⊆ C := by
    intro x hx
    obtain ⟨v, hv, hxv, hvC⟩ := (basicClopen_basis B).exists_subset_of_mem_open hx hC.isOpen
    obtain ⟨S, rfl⟩ := hv
    exact ⟨S, hxv, hvC⟩
  haveI : Nonempty (BSet B) := ⟨⟨∅, empty_mem B⟩⟩
  choose! S hxS hSC using hloc
  let S' : gammaRemainder B → BSet B := fun x => if x ∈ C then S x else ⟨∅, empty_mem B⟩
  have hS'C : ∀ x, basicClopen B (S' x) ⊆ C := by
    intro x
    by_cases hx : x ∈ C
    · simp only [S', if_pos hx]; exact hSC x hx
    · simp only [S', if_neg hx, basicClopen_empty]; exact Set.empty_subset _
  obtain ⟨t, ht⟩ := hC.isClosed.isCompact.elim_finite_subcover
    (fun x => basicClopen B (S' x)) (fun x => (basicClopen_isClopen B (S' x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨x, by simp only [S', if_pos hx]; exact hxS x hx⟩)
  obtain ⟨T, hT⟩ := exists_basicClopen_biUnion B t S'
  refine ⟨T, ?_⟩
  rw [hT]
  apply Set.Subset.antisymm ht
  exact Set.iUnion₂_subset fun x _ => hS'C x

/-! ## Indicators and idempotents -/

/-- The indicator of a clopen set of regimes. -/
noncomputable def clopenInd {W : Set (gammaRemainder B)} (hW : IsClopen W) :
    C(gammaRemainder B, ℚ⸨X⸩) :=
  ⟨fun U => if U ∈ W then 1 else 0,
    continuous_ite_clopen hW (g := fun _ => (1 : ℚ⸨X⸩)) (h := fun _ => (0 : ℚ⸨X⸩))
      (fun _ _ => continuousAt_const) (fun _ _ => continuousAt_const)⟩

/-- The indicator `1_Ŝ` of a basic clopen. -/
noncomputable def basicInd (S : BSet B) : C(gammaRemainder B, ℚ⸨X⸩) :=
  clopenInd B (basicClopen_isClopen B S)

theorem basicInd_apply (S : BSet B) (U : gammaRemainder B) :
    basicInd B S U = if U.1.Mem S then 1 else 0 := rfl

theorem basicInd_isIdempotentElem (S : BSet B) : IsIdempotentElem (basicInd B S) := by
  show basicInd B S * basicInd B S = basicInd B S
  ext U : 1
  show (if U.1.Mem S then (1 : ℚ⸨X⸩) else 0) * (if U.1.Mem S then 1 else 0) =
    if U.1.Mem S then 1 else 0
  split_ifs <;> simp

theorem basicInd_inter (S T : BSet B) :
    basicInd B ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ = basicInd B S * basicInd B T := by
  ext U : 1
  show (if U.1.Mem ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ then (1 : ℚ⸨X⸩) else 0) =
    (if U.1.Mem S then 1 else 0) * (if U.1.Mem T then 1 else 0)
  simp only [mem_inter_iff]
  split_ifs <;> simp_all

theorem basicInd_compl (S : BSet B) :
    basicInd B ⟨S.1ᶜ, B.compl_mem S.2⟩ = 1 - basicInd B S := by
  ext U : 1
  show (if U.1.Mem ⟨S.1ᶜ, B.compl_mem S.2⟩ then (1 : ℚ⸨X⸩) else 0) =
    1 - (if U.1.Mem S then 1 else 0)
  simp only [GammaUltrafilter.compl_mem_iff_not_mem]
  split_ifs <;> simp

/-- `1_Ŝ = 1_T̂` exactly when `S` and `T` differ by a finite set. -/
theorem basicInd_eq_iff (S T : BSet B) :
    basicInd B S = basicInd B T ↔ (symmDiff S.1 T.1).Finite := by
  rw [← basicClopen_eq_iff]
  constructor
  · intro h
    ext U
    have hU := DFunLike.congr_fun h U
    rw [basicInd_apply, basicInd_apply] at hU
    show U.1.Mem S ↔ U.1.Mem T
    by_cases h1 : U.1.Mem S <;> by_cases h2 : U.1.Mem T <;> simp_all
  · intro h
    ext U : 1
    rw [basicInd_apply, basicInd_apply]
    have : U.1.Mem S ↔ U.1.Mem T := Set.ext_iff.mp h U
    simp only [this]

/-- **Idempotents.**  The idempotents of `C(X_B, ℚ((t)))` are exactly the
indicators of the basic clopens. -/
theorem isIdempotentElem_iff (e : C(gammaRemainder B, ℚ⸨X⸩)) :
    IsIdempotentElem e ↔ ∃ S : BSet B, e = basicInd B S := by
  haveI := laurent_t1
  constructor
  · intro he
    have he' : e * e = e := he
    have hd : ∀ U, e U = 0 ∨ e U = 1 := by
      intro U
      have h := DFunLike.congr_fun he' U
      have h' : e U * e U = e U := h
      have h0 : e U * (e U - 1) = 0 := by rw [mul_sub, mul_one, h', sub_self]
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (sub_eq_zero.mp h1)
    have hclosed : IsClosed (e ⁻¹' {1}) := isClosed_singleton.preimage e.continuous
    have hopen : IsOpen (e ⁻¹' {1}) := by
      have hc : e ⁻¹' {1} = (e ⁻¹' {0})ᶜ := by
        ext U
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        rcases hd U with h | h <;> simp [h]
      rw [hc]
      exact (isClosed_singleton.preimage e.continuous).isOpen_compl
    obtain ⟨S, hS⟩ := isClopen_eq_basicClopen B ⟨hclosed, hopen⟩
    refine ⟨S, ?_⟩
    ext U : 1
    show e U = if U ∈ basicClopen B S then 1 else 0
    rw [← hS]
    rcases hd U with h | h
    · have hU : U ∉ e ⁻¹' {1} := by simp [h]
      rw [if_neg hU, h]
    · have hU : U ∈ e ⁻¹' {1} := by simp [h]
      rw [if_pos hU, h]
  · rintro ⟨S, rfl⟩
    exact basicInd_isIdempotentElem B S

/-! ## Units and zero divisors -/

/-- **Units.**  A function is a unit exactly when it vanishes at no regime. -/
theorem isUnit_iff (f : C(gammaRemainder B, ℚ⸨X⸩)) :
    IsUnit f ↔ ∀ U, f U ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ U h
    have h2 : (u : C(gammaRemainder B, ℚ⸨X⸩)) U *
        ((u⁻¹ : (C(gammaRemainder B, ℚ⸨X⸩))ˣ) : C(gammaRemainder B, ℚ⸨X⸩)) U = 1 :=
      DFunLike.congr_fun u.mul_inv U
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  · intro h
    refine ⟨⟨f, ⟨fun U => (f U)⁻¹, f.continuous.inv₀ h⟩, ?_, ?_⟩, rfl⟩
    · ext U : 1; exact mul_inv_cancel₀ (h U)
    · ext U : 1; exact inv_mul_cancel₀ (h U)

/-- The even numbers, as a member of every governing structure. -/
def evenSet : BSet B :=
  ⟨{n | n % 2 = 0}, B.eventuallyPeriodic_mem ⟨fun n => decide (n % 2 = 0),
    by ext n; simp, 0, 2, by norm_num, fun n _ => by simp [Nat.add_mod_right]⟩⟩

/-- **Zero divisors.**  `C(X_B, ℚ((t)))` is not an integral domain. -/
theorem exists_zero_divisors :
    ∃ f g : C(gammaRemainder B, ℚ⸨X⸩), f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0 := by
  have hEinf : (evenSet B).1.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
      (fun a b hab => by have h2 : 2 * a = 2 * b := hab; omega)
      (fun k => by show 2 * k % 2 = 0; omega)
  have hOinf : ((evenSet B).1ᶜ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b hab => by have h2 : 2 * a + 1 = 2 * b + 1 := hab; omega)
      (fun k => by show ¬ ((2 * k + 1) % 2 = 0); omega)
  obtain ⟨U, hU⟩ := exists_free_ultrafilter_containing B (evenSet B).2 hEinf
  obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B (B.compl_mem (evenSet B).2) hOinf
  refine ⟨basicInd B (evenSet B), basicInd B ⟨(evenSet B).1ᶜ, B.compl_mem (evenSet B).2⟩,
    ?_, ?_, ?_⟩
  · intro h0
    have h := DFunLike.congr_fun h0 U
    rw [basicInd_apply, if_pos hU] at h
    exact one_ne_zero h
  · intro h0
    have h := DFunLike.congr_fun h0 V
    rw [basicInd_apply, if_pos hV] at h
    exact one_ne_zero h
  · rw [basicInd_compl, mul_sub, mul_one,
      (basicInd_isIdempotentElem B (evenSet B)).eq, sub_self]

/-! ## Maximal ideals -/

/-- Evaluation at a regime. -/
noncomputable def evalHom (U : gammaRemainder B) : C(gammaRemainder B, ℚ⸨X⸩) →+* ℚ⸨X⸩ where
  toFun f := f U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The kernel of evaluation at a regime. -/
noncomputable def evalIdeal (U : gammaRemainder B) : Ideal C(gammaRemainder B, ℚ⸨X⸩) :=
  RingHom.ker (evalHom B U)

theorem mem_evalIdeal (U : gammaRemainder B) (f : C(gammaRemainder B, ℚ⸨X⸩)) :
    f ∈ evalIdeal B U ↔ f U = 0 :=
  RingHom.mem_ker

theorem evalIdeal_isMaximal (U : gammaRemainder B) : (evalIdeal B U).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨ContinuousMap.const _ c, rfl⟩)

/-- An ideal contained in no evaluation kernel is the whole ring. -/
theorem eq_top_of_forall_not_le (I : Ideal C(gammaRemainder B, ℚ⸨X⸩))
    (h : ∀ U, ¬ I ≤ evalIdeal B U) : I = ⊤ := by
  haveI := laurent_t1
  have hpick : ∀ U, ∃ f ∈ I, f U ≠ 0 := by
    intro U
    obtain ⟨f, hfI, hf⟩ := SetLike.not_le_iff_exists.mp (h U)
    exact ⟨f, hfI, fun h0 => hf ((mem_evalIdeal B U f).mpr h0)⟩
  choose f hfI hf using hpick
  have hloc : ∀ U, ∃ S : BSet B, U ∈ basicClopen B S ∧
      ∀ V ∈ basicClopen B S, f U V ≠ 0 := by
    intro U
    have hopen : IsOpen ((f U) ⁻¹' ({0}ᶜ)) :=
      isOpen_compl_singleton.preimage (f U).continuous
    obtain ⟨v, hv, hUv, hvsub⟩ := (basicClopen_basis B).exists_subset_of_mem_open
      (show U ∈ (f U) ⁻¹' ({0}ᶜ) from hf U) hopen
    obtain ⟨S, rfl⟩ := hv
    exact ⟨S, hUv, fun V hV => hvsub hV⟩
  choose S hUS hSf using hloc
  have hind : ∀ U, basicInd B (S U) ∈ I := by
    intro U
    let H : C(gammaRemainder B, ℚ⸨X⸩) :=
      ⟨fun V => if V ∈ basicClopen B (S U) then (f U V)⁻¹ else 0,
        continuous_ite_clopen (basicClopen_isClopen B (S U))
          (g := fun V => (f U V)⁻¹) (h := fun _ => (0 : ℚ⸨X⸩))
          (fun V hV => (f U).continuous.continuousAt.inv₀ (hSf U V hV))
          (fun _ _ => continuousAt_const)⟩
    have hH : basicInd B (S U) = H * f U := by
      ext V : 1
      show (if V ∈ basicClopen B (S U) then (1 : ℚ⸨X⸩) else 0) =
        (if V ∈ basicClopen B (S U) then (f U V)⁻¹ else 0) * f U V
      split_ifs with hV
      · exact (inv_mul_cancel₀ (hSf U V hV)).symm
      · simp
    rw [hH]
    exact I.mul_mem_left H (hfI U)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U => basicClopen B (S U)) (fun U => (basicClopen_isClopen B (S U)).isOpen)
    (fun U _ => Set.mem_iUnion.mpr ⟨U, hUS U⟩)
  have hprod := one_sub_prod_one_sub_mem I t (fun U => basicInd B (S U))
    (fun U _ => hind U)
  have hzero : ∏ U ∈ t, (1 - basicInd B (S U)) = 0 := by
    ext V : 1
    obtain ⟨U, hUt, hVU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ V))
    have hev : evalHom B V (∏ U ∈ t, (1 - basicInd B (S U))) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero hUt (by
        show (1 : ℚ⸨X⸩) - (if V ∈ basicClopen B (S U) then 1 else 0) = 0
        rw [if_pos hVU, sub_self])
    exact hev
  rw [hzero, sub_zero] at hprod
  exact (Ideal.eq_top_iff_one I).mpr hprod

/-- **Maximal ideals.**  The maximal ideals of `C(X_B, ℚ((t)))` are exactly the
kernels of evaluation at regimes. -/
theorem isMaximal_iff_eq_evalIdeal (I : Ideal C(gammaRemainder B, ℚ⸨X⸩)) :
    I.IsMaximal ↔ ∃ U, I = evalIdeal B U := by
  constructor
  · intro hI
    by_contra hne
    push_neg at hne
    apply hI.ne_top
    apply eq_top_of_forall_not_le
    intro U hle
    exact hne U (hI.eq_of_le (evalIdeal_isMaximal B U).ne_top hle)
  · rintro ⟨U, rfl⟩
    exact evalIdeal_isMaximal B U

/-- Functions separate regimes. -/
theorem eq_of_forall_eq_zero_iff {U V : gammaRemainder B}
    (h : ∀ f : C(gammaRemainder B, ℚ⸨X⸩), f U = 0 ↔ f V = 0) : U = V := by
  by_contra hne
  obtain ⟨S, hU, hV⟩ := exists_separating B hne
  have h1 := (h (basicInd B S)).mpr (by rw [basicInd_apply, if_neg hV])
  rw [basicInd_apply, if_pos hU] at h1
  exact one_ne_zero h1

/-- Distinct regimes have distinct evaluation kernels. -/
theorem evalIdeal_injective : Function.Injective (evalIdeal B) := by
  intro U V h
  apply eq_of_forall_eq_zero_iff B
  intro f
  rw [← mem_evalIdeal, ← mem_evalIdeal, h]

/-! ## Classification -/

variable (B' : GoverningStructure)

theorem exists_point_of_surjective (e : C(gammaRemainder B', ℚ⸨X⸩) →+* C(gammaRemainder B, ℚ⸨X⸩))
    (he : Function.Surjective e) (U : gammaRemainder B) :
    ∃ V : gammaRemainder B', Ideal.comap e (evalIdeal B U) = evalIdeal B' V := by
  haveI : (evalIdeal B U).IsMaximal := evalIdeal_isMaximal B U
  exact (isMaximal_iff_eq_evalIdeal B' _).mp (Ideal.comap_isMaximal_of_surjective (f := e) he)

/-- The map on regimes induced by a surjective ring homomorphism. -/
noncomputable def pointMap (e : C(gammaRemainder B', ℚ⸨X⸩) →+* C(gammaRemainder B, ℚ⸨X⸩))
    (he : Function.Surjective e) (U : gammaRemainder B) : gammaRemainder B' :=
  Classical.choose (exists_point_of_surjective B B' e he U)

theorem pointMap_spec (e : C(gammaRemainder B', ℚ⸨X⸩) →+* C(gammaRemainder B, ℚ⸨X⸩))
    (he : Function.Surjective e) (U : gammaRemainder B) (g : C(gammaRemainder B', ℚ⸨X⸩)) :
    g (pointMap B B' e he U) = 0 ↔ e g U = 0 := by
  have hs := Classical.choose_spec (exists_point_of_surjective B B' e he U)
  rw [← mem_evalIdeal B', ← mem_evalIdeal B, pointMap, ← hs, Ideal.mem_comap]

theorem continuous_pointMap (e : C(gammaRemainder B', ℚ⸨X⸩) →+* C(gammaRemainder B, ℚ⸨X⸩))
    (he : Function.Surjective e) : Continuous (pointMap B B' e he) := by
  haveI := laurent_t1
  rw [(basicClopen_basis B').continuous_iff]
  rintro s ⟨S, rfl⟩
  have hpre : pointMap B B' e he ⁻¹' basicClopen B' S =
      (e (basicInd B' S)) ⁻¹' ({0}ᶜ) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hU h0
      have hU' : (pointMap B B' e he U).1.Mem S := hU
      have h1 := (pointMap_spec B B' e he U (basicInd B' S)).mpr h0
      rw [basicInd_apply, if_pos hU'] at h1
      exact one_ne_zero h1
    · intro hne
      by_contra hU
      have hU' : ¬ (pointMap B B' e he U).1.Mem S := hU
      apply hne
      apply (pointMap_spec B B' e he U (basicInd B' S)).mp
      rw [basicInd_apply, if_neg hU']
  rw [hpre]
  exact isOpen_compl_singleton.preimage (e (basicInd B' S)).continuous

/-- Composition with a homeomorphism of regime spaces is a ring isomorphism. -/
noncomputable def compHomeomorphRingEquiv (h : gammaRemainder B ≃ₜ gammaRemainder B') :
    C(gammaRemainder B, ℚ⸨X⸩) ≃+* C(gammaRemainder B', ℚ⸨X⸩) where
  toFun f := f.comp (h.symm : C(gammaRemainder B', gammaRemainder B))
  invFun g := g.comp (h : C(gammaRemainder B, gammaRemainder B'))
  left_inv f := by ext U : 1; simp
  right_inv g := by ext V : 1; simp
  map_mul' f g := by ext V : 1; rfl
  map_add' f g := by ext V : 1; rfl

/-- **Classification, function-ring form.**  `C(X_B, ℚ((t)))` and
`C(X_B', ℚ((t)))` are isomorphic rings iff `X_B` and `X_B'` are homeomorphic. -/
theorem nonempty_ringEquiv_iff :
    Nonempty (C(gammaRemainder B, ℚ⸨X⸩) ≃+* C(gammaRemainder B', ℚ⸨X⸩)) ↔
      Nonempty (gammaRemainder B ≃ₜ gammaRemainder B') := by
  constructor
  · rintro ⟨φ⟩
    let ψ := pointMap B B' (φ.symm : C(gammaRemainder B', ℚ⸨X⸩) →+* _) φ.symm.surjective
    let ψ' := pointMap B' B (φ : C(gammaRemainder B, ℚ⸨X⸩) →+* _) φ.surjective
    have hl : ∀ U, ψ' (ψ U) = U := by
      intro U
      apply eq_of_forall_eq_zero_iff B
      intro f
      rw [pointMap_spec, pointMap_spec]
      simp
    have hr : ∀ V, ψ (ψ' V) = V := by
      intro V
      apply eq_of_forall_eq_zero_iff B'
      intro g
      rw [pointMap_spec, pointMap_spec]
      simp
    exact ⟨⟨⟨ψ, ψ', hl, hr⟩,
      continuous_pointMap B B' (φ.symm : C(gammaRemainder B', ℚ⸨X⸩) →+* _) φ.symm.surjective,
      continuous_pointMap B' B (φ : C(gammaRemainder B, ℚ⸨X⸩) →+* _) φ.surjective⟩⟩
  · rintro ⟨h⟩
    exact ⟨compHomeomorphRingEquiv B B' h⟩

/-- **Classification.**  The quotient rings `A_B = S(B)/flat` and `A_B'` are
isomorphic iff the spaces of regimes `X_B` and `X_B'` are homeomorphic. -/
theorem nonempty_quotientRingEquiv_iff :
    Nonempty ((SGammaSubring B ⧸ RingHom.ker (SGammaPhi B)) ≃+*
      (SGammaSubring B' ⧸ RingHom.ker (SGammaPhi B'))) ↔
      Nonempty (gammaRemainder B ≃ₜ gammaRemainder B') := by
  rw [← nonempty_ringEquiv_iff B B']
  constructor
  · rintro ⟨φ⟩
    exact ⟨((theorem_gamma B).symm.trans φ).trans (theorem_gamma B')⟩
  · rintro ⟨ψ⟩
    exact ⟨((theorem_gamma B).trans ψ).trans (theorem_gamma B').symm⟩

end QPCF.Gamma
