import Mathlib

/-! # γ₁: governing structures and their hand-rolled spectra -/

namespace QPCF.Gamma

open Set Filter Topology
set_option autoImplicit false

/-- A set is eventually periodic when it has a Boolean characteristic function
which is periodic beyond a threshold. The Boolean witness makes membership
explicitly decidable. -/
def EventuallyPeriodic (S : Set ℕ) : Prop :=
  ∃ χ : ℕ → Bool, S = {n | χ n = true} ∧
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → χ (n + p) = χ n

lemma eventuallyPeriodic_compl {S : Set ℕ} (hS : EventuallyPeriodic S) :
    EventuallyPeriodic Sᶜ := by
      -- By definition of $EventuallyPeriodic$, there exist $\chi$, $N$, and $p$ such that $S$ is the set of $n$ where $\chi(n)$ is true.
      obtain ⟨χ, hχ⟩ := hS;
      use fun n => !χ n; simp_all +decide [ Set.ext_iff ] ;

lemma eventuallyPeriodic_union {S T : Set ℕ}
    (hS : EventuallyPeriodic S) (hT : EventuallyPeriodic T) :
    EventuallyPeriodic (S ∪ T) := by
      obtain ⟨ χS, rfl, NS, pS, hpS, hS ⟩ := hS
      obtain ⟨ χT, rfl, NT, pT, hpT, hT ⟩ := hT;
      refine' ⟨ fun n => χS n || χT n, _, _ ⟩;
      · grind;
      · refine' ⟨ Max.max NS NT, pS * pT, Nat.mul_pos hpS hpT, fun n hn => _ ⟩;
        -- By periodicity, we have χS (n + pS * pT) = χS n and χT (n + pS * pT) = χT n.
        have h_periodic_S : χS (n + pS * pT) = χS n := by
          exact Nat.recOn pT ( by norm_num ) fun k hk => by rw [ Nat.mul_succ, ← add_assoc, hS _ ( by nlinarith [ Nat.le_max_left NS NT, Nat.le_max_right NS NT ] ), hk ] ;
        have h_periodic_T : χT (n + pS * pT) = χT n := by
          exact Nat.recOn pS ( by norm_num ) fun k hk => by rw [ Nat.succ_mul, ← add_assoc, hT _ ( by nlinarith [ Nat.le_max_right NS NT ] ), hk ] ;
        aesop

lemma eventuallyPeriodic_inter {S T : Set ℕ}
    (hS : EventuallyPeriodic S) (hT : EventuallyPeriodic T) :
    EventuallyPeriodic (S ∩ T) := by
      obtain ⟨ χ_S, hχ_S, N_S, p_S, hp_S, h_period_S ⟩ := hS
      obtain ⟨ χ_T, hχ_T, N_T, p_T, hp_T, h_period_T ⟩ := hT
      use fun n => χ_S n && χ_T n;
      refine' ⟨ _, N_S + N_T, p_S * p_T, mul_pos hp_S hp_T, _ ⟩;
      · grind;
      · intro n hn
        have h_period_S_n : χ_S (n + p_S * p_T) = χ_S n := by
          exact Nat.recOn p_T ( by norm_num ) fun k hk => by rw [ Nat.mul_succ, ← add_assoc, h_period_S _ ( by nlinarith ), hk ] ;
        have h_period_T_n : χ_T (n + p_S * p_T) = χ_T n := by
          exact Nat.recOn p_S ( by norm_num ) fun k hk => by rw [ Nat.succ_mul, ← add_assoc, h_period_T _ ( by nlinarith ), hk ] ;
        simp [h_period_S_n, h_period_T_n]

/-- A governing structure is a Boolean algebra of subsets of `ℕ` containing
all eventually periodic sets. -/
structure GoverningStructure where
  carrier : Set (Set ℕ)
  eventuallyPeriodic_mem : ∀ {S}, EventuallyPeriodic S → S ∈ carrier
  compl_mem : ∀ {S}, S ∈ carrier → Sᶜ ∈ carrier
  union_mem : ∀ {S T}, S ∈ carrier → T ∈ carrier → S ∪ T ∈ carrier
  inter_mem : ∀ {S T}, S ∈ carrier → T ∈ carrier → S ∩ T ∈ carrier

instance : SetLike GoverningStructure (Set ℕ) where
  coe B := B.carrier
  coe_injective' _ _ h := by cases ‹GoverningStructure›; cases ‹GoverningStructure›; simp_all

/-- The bottom governing structure: eventually periodic subsets of `ℕ`. -/
def EP : GoverningStructure where
  carrier := {S | EventuallyPeriodic S}
  eventuallyPeriodic_mem := by intro S h; exact h
  compl_mem := eventuallyPeriodic_compl
  union_mem := eventuallyPeriodic_union
  inter_mem := eventuallyPeriodic_inter

/-- The top governing structure: the full powerset of `ℕ`. -/
def powerset : GoverningStructure where
  carrier := Set.univ
  eventuallyPeriodic_mem := by simp
  compl_mem := by simp
  union_mem := by simp
  inter_mem := by simp

instance : Top GoverningStructure := ⟨powerset⟩

@[simp] theorem mem_powerset (S : Set ℕ) : S ∈ powerset := by
  change S ∈ (Set.univ : Set (Set ℕ))
  simp

@[simp] theorem mem_top (S : Set ℕ) : S ∈ (⊤ : GoverningStructure) := mem_powerset S

/-
The universal set belongs to every governing structure.
-/
theorem univ_mem (B : GoverningStructure) : (Set.univ : Set ℕ) ∈ B := by
  convert B.eventuallyPeriodic_mem _;
  exact ⟨ fun _ => Bool.true, by norm_num, 0, 1, by norm_num ⟩

/-
The empty set belongs to every governing structure.
-/
theorem empty_mem (B : GoverningStructure) : (∅ : Set ℕ) ∈ B := by
  simpa using B.compl_mem ( univ_mem B )

/-
Every finite set belongs to every governing structure.
-/
theorem finite_mem (B : GoverningStructure) {S : Set ℕ} (hS : S.Finite) : S ∈ B := by
  by_contra h_contra;
  -- Since $S$ is finite, we can write it as a finite union of singletons.
  have h_union : ∃ T : Finset ℕ, S = ⋃ n ∈ T, {n} := by
    exact ⟨ hS.toFinset, by simpa ⟩;
  -- Since $B$ is a governing structure, it contains all finite unions of singletons.
  have h_singleton_mem : ∀ n : ℕ, {n} ∈ B := by
    intro n
    have h_singleton_periodic : EventuallyPeriodic {n} := by
      use fun m => m = n;
      exact ⟨ by aesop, n + 1, 1, by norm_num, fun m hm => by aesop ⟩
    exact B.eventuallyPeriodic_mem h_singleton_periodic;
  -- Since $B$ is a governing structure, it is closed under finite unions.
  have h_union_mem : ∀ (T : Finset ℕ), (⋃ n ∈ T, {n}) ∈ B := by
    intro T;
    induction' T using Finset.induction with n T hnT ih;
    · convert B.compl_mem ( univ_mem B ) using 1 ; aesop;
    · convert B.union_mem ( h_singleton_mem n ) ih using 1 ; aesop;
  exact h_contra <| h_union.choose_spec ▸ h_union_mem _

/-
Every cofinite set belongs to every governing structure.
-/
theorem cofinite_mem (B : GoverningStructure) {S : Set ℕ} (hS : Sᶜ.Finite) : S ∈ B := by
  convert B.compl_mem ( finite_mem B hS ) using 1 ; aesop

end QPCF.Gamma

/-! # γ₁: the spectrum of a governing structure -/

namespace QPCF.Gamma

open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (B : GoverningStructure)

abbrev BSet := {S : Set ℕ // S ∈ B}

/-- A hand-rolled ultrafilter on the Boolean algebra `B`. -/
structure GammaUltrafilter where
  Mem : BSet B → Prop
  empty_not_mem : ¬ Mem ⟨∅, empty_mem B⟩
  inter_mem : ∀ {S T : BSet B}, Mem S → Mem T →
    Mem ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩
  superset_mem : ∀ {S T : BSet B}, S.1 ⊆ T.1 → Mem S → Mem T
  decisive : ∀ S : BSet B, Mem S ∨ Mem ⟨S.1ᶜ, B.compl_mem S.2⟩

namespace GammaUltrafilter

variable {B}

@[ext] theorem ext {U V : GammaUltrafilter B} (h : ∀ S, U.Mem S ↔ V.Mem S) : U = V := by
  cases U ; cases V ; aesop

theorem univ_mem (U : GammaUltrafilter B) : U.Mem ⟨Set.univ, univ_mem B⟩ := by
  obtain h | h := U.decisive ⟨ Set.univ, QPCF.Gamma.univ_mem B ⟩;
  · exact h;
  · convert U.superset_mem _ h;
    exact Set.subset_univ _

theorem compl_mem_iff_not_mem (U : GammaUltrafilter B) (S : BSet B) :
    U.Mem ⟨S.1ᶜ, B.compl_mem S.2⟩ ↔ ¬ U.Mem S := by
      constructor <;> intro h;
      · intro h';
        exact U.empty_not_mem ( by simpa using U.inter_mem h' h );
      · exact U.decisive S |> Or.resolve_left <| h

/-- Freeness means membership of every cofinite member of `B`. -/
def IsFree (U : GammaUltrafilter B) : Prop :=
  ∀ S : BSet B, S.1ᶜ.Finite → U.Mem S

/-- Characteristic-function embedding into the discrete Boolean cube. -/
noncomputable def code (U : GammaUltrafilter B) : BSet B → Bool :=
  fun S => @decide (U.Mem S) (Classical.propDecidable _)

lemma code_injective : Function.Injective (code (B := B)) := by
  intro U V hUV;
  apply GammaUltrafilter.ext;
  simp_all +decide [ funext_iff, GammaUltrafilter.code ]

end GammaUltrafilter

/-- The free spectrum. Its topology is induced by the characteristic-function
embedding into the product of discrete copies of `Bool`. -/
def gammaRemainder := {U : GammaUltrafilter B // U.IsFree}

noncomputable def remainderCode (U : gammaRemainder B) : BSet B → Bool := U.1.code

instance : TopologicalSpace (gammaRemainder B) :=
  TopologicalSpace.induced (remainderCode B) inferInstance

lemma remainderCode_injective : Function.Injective (remainderCode B) := by
  -- By definition of `remainderCode`, we know that it is injective.
  intro U V hUV;
  apply Subtype.ext; apply GammaUltrafilter.ext; simp_all +decide [ funext_iff, GammaUltrafilter.code ] ;
  convert hUV using 1;
  simp +decide [ remainderCode, GammaUltrafilter.code ]

/-
The product embedding has closed image.
-/
theorem remainderCode_isClosed_range : IsClosed (Set.range (remainderCode B)) := by
  refine' isClosed_iff_nhds.2 fun f hf => _;
  -- Given that f is in the closure of the range of remainderCode, we need to show that f satisfies the conditions to be the code of some free ultrafilter.
  have h_conditions : (∀ S : BSet B, S.1ᶜ.Finite → f S = true) ∧ (f ⟨∅, empty_mem B⟩ = false) ∧ (∀ S T : BSet B, f S = true → f T = true → f ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ = true) ∧ (∀ S T : BSet B, S.1 ⊆ T.1 → f S = true → f T = true) ∧ (∀ S : BSet B, f S = true ∨ f ⟨S.1ᶜ, B.compl_mem S.2⟩ = true) := by
    refine' ⟨ _, _, _, _, _ ⟩;
    · intro S hS;
      contrapose! hf;
      refine' ⟨ { g : BSet B → Bool | g S = false }, _, _ ⟩ <;> simp_all +decide [ Set.ext_iff ];
      · rw [ nhds_pi ];
        simp +decide [ Filter.mem_pi, hf ];
        exact ⟨ { S }, by simp +decide, fun _ => { f ‹_› }, by aesop ⟩;
      · intro x hx U hU; have := U.2 S hS; simp_all +decide [ funext_iff, remainderCode ] ;
        exact absurd ( hU _ S.2 ) ( by simp +decide [ hx, GammaUltrafilter.code, this ] );
    · contrapose! hf;
      refine' ⟨ { g : BSet B → Bool | g ⟨ ∅, empty_mem B ⟩ = true }, _, _ ⟩ <;> simp_all +decide [ Set.ext_iff ];
      · refine' IsOpen.mem_nhds _ _ <;> norm_num [ hf ];
        refine' isOpen_pi_iff.mpr _;
        exact fun g hg => ⟨ { ⟨ ∅, empty_mem B ⟩ }, fun _ => { true }, by aesop ⟩;
      · intro x hx y hy; have := congr_fun hy ⟨ ∅, empty_mem B ⟩ ; simp_all +decide [ GammaUltrafilter.empty_not_mem ] ;
        have := y.1.empty_not_mem; simp_all +decide [ remainderCode ] ;
        unfold GammaUltrafilter.code at hy; aesop;
    · intro S T hS hT;
      contrapose! hf;
      refine' ⟨ { g : BSet B → Bool | g S = true ∧ g T = true ∧ g ⟨ S.1 ∩ T.1, B.inter_mem S.2 T.2 ⟩ = false }, _, _ ⟩ <;> simp_all +decide [ Set.ext_iff ];
      · rw [ mem_nhds_iff ];
        refine' ⟨ { g : BSet B → Bool | g S = true ∧ g T = true ∧ g ⟨ S.1 ∩ T.1, B.inter_mem S.2 T.2 ⟩ = false }, _, _, _ ⟩ <;> norm_num [ hS, hT, hf ];
        -- The set {g | g S = true ∧ g T = true ∧ g ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ = false} is open because it is the intersection of three open sets.
        have h_open : IsOpen {g : BSet B → Bool | g S = true} ∧ IsOpen {g : BSet B → Bool | g T = true} ∧ IsOpen {g : BSet B → Bool | g ⟨S.1 ∩ T.1, B.inter_mem S.2 T.2⟩ = false} := by
          refine' ⟨ _, _, _ ⟩;
          · -- The set {g | g S = true} is open because it is the preimage of the open set {true} under the continuous function g ↦ g S.
            have h_open : IsOpen {g : BSet B → Bool | g S = true} := by
              have h_cont : Continuous (fun g : BSet B → Bool => g S) := by
                exact continuous_apply S
              exact h_cont.isOpen_preimage { true } ( by simp +decide );
            exact h_open;
          · rw [ isOpen_pi_iff ];
            exact fun g hg => ⟨ { T }, fun _ => { true }, by aesop ⟩;
          · rw [ isOpen_pi_iff ];
            intro g hg; use { ⟨ S.1 ∩ T.1, B.inter_mem S.2 T.2 ⟩ } ; use fun _ => { false } ; aesop;
        exact IsOpen.inter h_open.1 ( IsOpen.inter h_open.2.1 h_open.2.2 );
      · intro x hxS hxT hxST U hU; have := congr_fun hU S; have := congr_fun hU T; have := congr_fun hU ⟨ S.1 ∩ T.1, B.inter_mem S.2 T.2 ⟩ ; simp_all +decide [ GammaUltrafilter.inter_mem ] ;
        have := U.1.inter_mem ( show U.1.Mem S from by
                                  have := congr_fun hU S; simp_all +decide [ remainderCode ] ;
                                  unfold GammaUltrafilter.code at hU; aesop; ) ( show U.1.Mem T from by
                                                                  have := congr_fun hU T; simp_all +decide [ remainderCode ] ;
                                                                  unfold GammaUltrafilter.code at hU; aesop; ) ; simp_all +decide [ remainderCode ] ;
        unfold GammaUltrafilter.code at hU; aesop;
    · intro S T hST hS;
      contrapose! hf;
      refine' ⟨ { g : BSet B → Bool | g S = true ∧ g T = false }, _, _ ⟩ <;> simp_all +decide [ Set.ext_iff ];
      · refine' IsOpen.mem_nhds _ _;
        · -- The set {g | g S = true ∧ g T = false} is open because it is the intersection of two open sets: {g | g S = true} and {g | g T = false}.
          have h_open : IsOpen {g : BSet B → Bool | g S = true} ∧ IsOpen {g : BSet B → Bool | g T = false} := by
            constructor <;> rw [ isOpen_pi_iff ];
            · exact fun g hg => ⟨ { S }, fun _ => { true }, by aesop ⟩;
            · exact fun g hg => ⟨ { T }, fun _ => { false }, by aesop ⟩;
          exact h_open.1.inter h_open.2;
        · aesop;
      · intro x hxS hxT U hU; have := congr_fun hU S; have := congr_fun hU T; simp_all +decide [ GammaUltrafilter.code ] ;
        have := U.1.superset_mem hST; simp_all +decide [ remainderCode ] ;
        unfold GammaUltrafilter.code at hU; aesop;
    · intro S
      by_contra h_contra
      push_neg at h_contra
      generalize_proofs at *;
      obtain ⟨ g, hg ⟩ := hf ( { g : BSet B → Bool | g S = false ∧ g ⟨ ( S : Set ℕ )ᶜ, by assumption ⟩ = false } ) ( by
        rw [ nhds_pi ];
        simp +decide [ Filter.mem_pi, h_contra ];
        use {S, ⟨(S : Set ℕ)ᶜ, by assumption⟩};
        refine' ⟨ Set.toFinite _, fun x => { f x }, _, _ ⟩ <;> simp_all +decide [ Set.subset_def ] )
      generalize_proofs at *;
      obtain ⟨ U, rfl ⟩ := hg.2; have := U.1.decisive S; simp_all +decide ;
      cases this <;> simp_all +decide [ remainderCode ]; all_goals unfold GammaUltrafilter.code at hg; aesop;
  -- Let's define the GammaUltrafilter U corresponding to f.
  obtain ⟨U, hU⟩ : ∃ U : GammaUltrafilter B, ∀ S : BSet B, U.Mem S = (f S = true) := by
    refine' ⟨ ⟨ fun S => f S = true, _, _, _, _ ⟩, _ ⟩ <;> aesop;
  use ⟨U, by
    intro S hS; specialize h_conditions; have := h_conditions.1 S hS; aesop;⟩
  generalize_proofs at *;
  ext S; simp [remainderCode, hU];
  unfold GammaUltrafilter.code; aesop;

/-
Compactness follows from closedness inside the compact Boolean cube.
-/
instance gammaRemainder_compact : CompactSpace (gammaRemainder B) := by
  -- Since $\gamma$ is a closed subset of a compact space, it is itself compact.
  have is_closed_subset : IsClosed (Set.range (remainderCode (B := B))) := by
    grind +suggestions;
  have h_compact_subset : CompactSpace (Set.range (remainderCode (B := B))) := by
    exact isCompact_iff_compactSpace.mp ( is_closed_subset.isCompact );
  have h_embedding : Topology.IsEmbedding (remainderCode (B := B)) := by
    refine' ⟨ _, _ ⟩; all_goals grind +suggestions;
  rw [ ← isCompact_univ_iff ];
  convert h_compact_subset.isCompact_univ.image ( show Continuous ( fun x : Set.range ( remainderCode B ) => ( h_embedding.toHomeomorph.symm x : gammaRemainder B ) ) from h_embedding.toHomeomorph.symm.continuous ) using 1 ; aesop

/-- The basic clopen selected by a member of the governing structure. -/
def basicClopen (S : BSet B) : Set (gammaRemainder B) := {U | U.1.Mem S}

theorem basicClopen_isClopen (S : BSet B) : IsClopen (basicClopen B S) := by
  constructor;
  · -- The set of ultrafilters containing $S$ is closed in the product topology.
    have h_closed : IsClosed {U : gammaRemainder B | U.1.Mem S} := by
      have h_preimage : {U : gammaRemainder B | U.1.Mem S} = (remainderCode B) ⁻¹' {x : BSet B → Bool | x S = true} := by
        ext; simp [remainderCode, GammaUltrafilter.code]
      exact h_preimage ▸ IsClosed.preimage ( show Continuous ( remainderCode B ) from continuous_induced_dom ) ( isClosed_eq ( continuous_apply _ ) continuous_const );
    exact h_closed;
  · convert ( isOpen_discrete { true } ) |> ( ·.preimage ( show Continuous fun U : gammaRemainder B => U.1.code S from ?_ ) ) using 1;
    · ext; simp [basicClopen, GammaUltrafilter.code];
    · convert continuous_apply S |> Continuous.comp <| continuous_induced_dom

/-
Basic clopens form a topological basis.
-/
theorem basicClopen_basis :
    TopologicalSpace.IsTopologicalBasis {s | ∃ S : BSet B, s = basicClopen B S} := by
      refine' TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds _ _ <;> simp_all +decide [ basicClopen ];
      · exact fun u x hx hu => by simpa [ hu ] using ( basicClopen_isClopen B ⟨ x, hx ⟩ ) |>.2;
      · intro U u hu hU
        obtain ⟨S, hS⟩ : ∃ S : Finset (BSet B), (remainderCode B) ⁻¹' {x : BSet B → Bool | ∀ s ∈ S, x s = (remainderCode B U) s} ⊆ u := by
          obtain ⟨ t, ht, rfl ⟩ := hU; simp_all +decide [ Set.subset_def ] ; (
          rw [ isOpen_pi_iff ] at ht; obtain ⟨ S, hS ⟩ := ht ( remainderCode B U ) hu; use S; aesop;)
        generalize_proofs at *; (
        -- Let $a$ be the intersection of all $S_i$ where $U$ selects $S_i$.
        obtain ⟨a, ha⟩ : ∃ a : BSet B, (∀ s ∈ S, (remainderCode B U) s = true → a.1 ⊆ s.1) ∧ (∀ s ∈ S, (remainderCode B U) s = false → a.1 ⊆ s.1ᶜ) ∧ U.1.Mem a := by
          have h_inter : ∀ (T : Finset (BSet B)), (∀ t ∈ T, U.1.Mem t) → ∃ a : BSet B, (∀ t ∈ T, a.1 ⊆ t.1) ∧ U.1.Mem a := by
            intro T hT; induction' T using Finset.induction with t T ih <;> simp_all +decide [ Finset.subset_iff ] ;
            · exact ⟨ Set.univ, univ_mem B, U.1.univ_mem ⟩;
            · obtain ⟨ a, ha₁, ha₂ ⟩ := ‹∃ a : Set ℕ, ( ∀ a_1 : Set ℕ, ∀ b : a_1 ∈ B, ⟨ a_1, b ⟩ ∈ T → a ⊆ a_1 ) ∧ ∃ x : a ∈ B, ( U.1.Mem ⟨ a, x ⟩ ) ›; use a ∩ t.1; simp_all +decide [ Set.subset_def ] ;
              exact ⟨ B.inter_mem ha₂.choose t.2, U.1.inter_mem ha₂.choose_spec hT.1 ⟩;
            · exact Classical.decEq _
          generalize_proofs at *; (
          obtain ⟨a, ha⟩ : ∃ a : BSet B, (∀ s ∈ S, (remainderCode B U) s = true → a.1 ⊆ s.1) ∧ (∀ s ∈ S, (remainderCode B U) s = false → a.1 ⊆ s.1ᶜ) ∧ U.1.Mem a := by
            have h_T : ∀ s ∈ S, U.1.Mem (if (remainderCode B U) s then s else ⟨s.1ᶜ, B.compl_mem s.2⟩) := by
              intro s hs; split_ifs <;> simp_all +decide [ remainderCode ] ;
              · unfold GammaUltrafilter.code at *; aesop;
              · have := U.1.decisive s; simp_all +decide [ GammaUltrafilter.code ] ;
            obtain ⟨a, ha⟩ : ∃ a : BSet B, (∀ s ∈ S, a.1 ⊆ (if (remainderCode B U) s then s else ⟨s.1ᶜ, B.compl_mem s.2⟩).1) ∧ U.1.Mem a := by
              convert h_inter ( S.image ( fun s => if remainderCode B U s = true then s else ⟨ s.1ᶜ, B.compl_mem s.2 ⟩ ) ) _ using 1 <;> simp_all +decide [ Finset.subset_iff ];
              · grind;
              · exact Classical.decEq _;
              · grind +ring
            generalize_proofs at *; (
            exact ⟨ a, fun s hs hs' => by simpa [ hs' ] using ha.1 s hs, fun s hs hs' => by simpa [ hs' ] using ha.1 s hs, ha.2 ⟩)
          generalize_proofs at *; (
          use a))
        generalize_proofs at *; (
        refine' ⟨ a.1, a.2, ha.2.2, fun V hV => hS _ ⟩ ; simp_all +decide [ remainderCode ] ;
        intro s hs hs'; by_cases h : ( U.1.code ⟨ s, hs ⟩ ) = true <;> simp_all +decide [ GammaUltrafilter.code ] ;
        · exact V.1.superset_mem ( ha.1 _ _ hs' h ) hV;
        · intro H; have := ha.2.1 s hs hs' h; have := this; simp_all +decide [ Set.subset_def ] ;
          have := V.1.compl_mem_iff_not_mem ⟨ s, hs ⟩ ; simp_all +decide [ GammaUltrafilter.code ] ;
          exact this ( V.1.superset_mem ( show a.1 ⊆ sᶜ from fun x hx => by have := ha.2.1 s hs hs' h x hx; aesop ) hV )))

/-
Free ultrafilters contain no finite member.
-/
theorem finite_not_mem (U : gammaRemainder B) (S : BSet B) (hS : S.1.Finite) :
    ¬ U.1.Mem S := by
      by_contra h_contra
      have h_compl : (U.1.Mem ⟨S.1ᶜ, B.compl_mem S.2⟩) := by
        exact U.2 _ ( by simpa );
      convert U.1.empty_not_mem ( by simpa using U.1.inter_mem h_contra h_compl ) using 1

/-
Every member of a free ultrafilter is infinite.
-/
theorem mem_infinite (U : gammaRemainder B) (S : BSet B) (hS : U.1.Mem S) :
    S.1.Infinite := by
      contrapose! hS;
      convert finite_not_mem B U S hS using 1

/-
A finite partition of a cofinite set has exactly one selected piece.
-/
theorem existsUnique_mem_finitePartition (U : gammaRemainder B) {ι : Type*}
    (s : Finset ι) (A : ι → BSet B)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) (fun i => (A i).1))
    (hcover : (⋃ i ∈ s, (A i).1)ᶜ.Finite) :
    ∃! i : ι, i ∈ s ∧ U.1.Mem (A i) := by
      -- By the properties of ultrafilters, since the union of the finite set is cofinite, at least one of the A_i must be selected.
      have h_exists : ∃ i ∈ s, U.1.Mem (A i) := by
        by_contra h_contra;
        -- By finite induction/intersection closure their finite intersection (complement of union) is selected.
        have h_inter : U.1.Mem ⟨(⋃ i ∈ s, (A i).1)ᶜ ∩ Set.univ, by
          convert B.compl_mem ( B.union_mem ( show ( ⋃ i ∈ s, ( A i : Set ℕ ) ) ∈ B from ?_ ) ( show ( ∅ : Set ℕ ) ∈ B from empty_mem B ) ) using 1 ; aesop;
          have h_union : ∀ (s : Finset ι), (⋃ i ∈ s, (A i).1) ∈ B := by
            intro s; induction s using Finset.induction <;> simp_all +decide ;
            · exact QPCF.Gamma.empty_mem B;
            · exact B.union_mem ( A _ |>.2 ) ‹_›;
            · exact Classical.decEq ι;
          exact h_union s⟩ := by
          all_goals generalize_proofs at *;
          have h_inter : ∀ (s : Finset ι), (∀ i ∈ s, U.1.Mem ⟨(A i).1ᶜ, B.compl_mem (A i).2⟩) → U.1.Mem ⟨(⋃ i ∈ s, (A i).1)ᶜ ∩ Set.univ, by
            induction s using Finset.induction <;> simp_all +decide [ Set.compl_iUnion ];
            · exact QPCF.Gamma.univ_mem B;
            · exact B.inter_mem ( B.compl_mem ( A _ |>.2 ) ) ‹_›;
            · exact Classical.decEq ι⟩ := by
            intro s hs; induction s using Finset.induction <;> simp_all +decide [ Set.compl_iUnion ] ;
            all_goals generalize_proofs at *;
            · exact U.1.univ_mem;
            · exact U.1.inter_mem hs.1 ‹_›;
            · exact Classical.decEq ι
          generalize_proofs at *;
          exact h_inter s fun i hi => by simpa using U.1.compl_mem_iff_not_mem _ |>.2 fun h => h_contra ⟨ i, hi, h ⟩ ;
        generalize_proofs at *;
        exact absurd ( mem_infinite B U _ h_inter ) ( Set.not_infinite.mpr <| hcover.subset fun x hx => hx.1 );
      obtain ⟨ i, hi, hi' ⟩ := h_exists; use i; refine' ⟨ ⟨ hi, hi' ⟩, _ ⟩ ; intro j hj; cases eq_or_ne i j <;> simp_all +decide [ Finset.disjoint_left, Set.PairwiseDisjoint ] ;
      have := hdisj hi hj.1 ‹_›; simp_all +decide [ Set.disjoint_left ] ;
      exact False.elim ( finite_not_mem B U ⟨ _, B.inter_mem ( A i |>.2 ) ( A j |>.2 ) ⟩ ( Set.Finite.subset ( Set.finite_singleton 0 ) ( by aesop ) ) ( by simpa using U.1.inter_mem hi' hj.2 ) )

/-
Every infinite member of `B` extends to a free `B`-ultrafilter.
-/
theorem exists_free_ultrafilter_containing {S : Set ℕ} (hSB : S ∈ B) (hS : S.Infinite) :
    ∃ U : gammaRemainder B, U.1.Mem ⟨S, hSB⟩ := by
      -- Use the ordinary Mathlib ultrafilter extension theorem on the family consisting of S and all cofinite subsets of ℕ. Its finite intersections are nonempty because S is infinite and deleting finitely many points leaves a point.
      obtain ⟨F, hF⟩ : ∃ F : Ultrafilter ℕ, S ∈ F.sets ∧ ∀ T : Set ℕ, Tᶜ.Finite → T ∈ F.sets := by
        have h_finite_inter_nonempty : ∀ T : Finset (Set ℕ), (↑T : Set (Set ℕ)) ⊆ {S} ∪ {T : Set ℕ | Tᶜ.Finite} → (⋂₀ (↑T : Set (Set ℕ))).Nonempty := by
          intro T hT;
          -- Since S is infinite, we can choose an element x in S that is not in any of the finite complements of the sets in T.
          obtain ⟨x, hxS, hxT⟩ : ∃ x ∈ S, ∀ T' ∈ T, T' ≠ S → x ∈ T' := by
            have h_finite_inter : Set.Finite (⋃ T' ∈ T, ⋃ (_ : T' ≠ S), T'ᶜ) := by
              exact Set.Finite.biUnion ( Finset.finite_toSet T ) fun x hx => by cases hT hx <;> aesop;
            exact Exists.elim ( hS.diff h_finite_inter |> Set.Infinite.nonempty ) fun x hx => ⟨ x, hx.1, fun T' hT' hT'' => by_contra fun hx' => hx.2 <| Set.mem_iUnion₂.mpr ⟨ T', hT', by aesop ⟩ ⟩;
          exact ⟨ x, by intro T' hT'; by_cases h : T' = S <;> aesop ⟩;
        obtain ⟨ F, hF ⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ( { S } ∪ { T : Set ℕ | Tᶜ.Finite } ) h_finite_inter_nonempty;
        exact ⟨ F, hF <| Set.mem_union_left _ <| Set.mem_singleton _, fun T hT => hF <| Set.mem_union_right _ hT ⟩;
      constructor;
      swap;
      constructor;
      rotate_left;
      constructor;
      rotate_left;
      case Mem => exact fun S => S.1 ∈ F.sets;
      exact fun { S T } hS hT => Filter.inter_mem hS hT;
      exact fun { S T } hST hS => Filter.mem_of_superset hS hST;
      exact fun S => F.mem_or_compl_mem _;
      exact hF.1;
      exact fun S hS => hF.2 _ hS;
      exact fun h => by simpa using F.empty_notMem h;

/-- Anti-vacuity guard, obtained by extending `Set.univ`. -/
noncomputable instance : Nonempty (gammaRemainder B) := by
  obtain ⟨U, _⟩ := exists_free_ultrafilter_containing B (univ_mem B) Set.infinite_univ
  exact ⟨U⟩

/-- Named form of the anti-vacuity guard for auditing and downstream use. -/
theorem gammaRemainder_nonempty : Nonempty (gammaRemainder B) := inferInstance

/-
A finite basic-clopen cover has cofinite union.
-/
theorem cofinite_union_of_basicClopen_cover {ι : Type*} (s : Finset ι)
    (A : ι → BSet B)
    (hcover : Set.univ ⊆ ⋃ i ∈ s, basicClopen B (A i)) :
    (⋃ i ∈ s, (A i).1)ᶜ.Finite := by
      -- By definition of union, if the union of A_i is not the entire space, then there exists some element not in any A_i.
      by_contra h_contra
      obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ i ∈ s, (A i).1 := by
        exact Set.Infinite.nonempty h_contra;
      obtain ⟨ U, hU ⟩ := QPCF.Gamma.exists_free_ultrafilter_containing B ( show ( ⋃ i ∈ s, ( A i : Set ℕ ) ) ᶜ ∈ B from by
                                                                              have h_compl : ∀ (s : Finset ι), (⋃ i ∈ s, (A i).1) ∈ B := by
                                                                                intro s; induction s using Finset.induction <;> simp_all +decide [ Set.compl_iUnion ] ;
                                                                                · exact QPCF.Gamma.empty_mem B;
                                                                                · exact B.union_mem ( A _ |>.2 ) ‹_›;
                                                                                · exact Classical.decEq ι;
                                                                              exact B.compl_mem ( h_compl s ) ) ( by
                                                                              exact h_contra )
      generalize_proofs at *;
      simp_all +decide [ Set.subset_def, basicClopen ];
      obtain ⟨ i, hi, hi' ⟩ := hcover U; have := U.1.compl_mem_iff_not_mem ( A i ) ; simp_all +decide [ Set.compl_iInter ] ;
      exact this ( U.1.superset_mem ( Set.iInter₂_subset i hi ) hU )

end QPCF.Gamma