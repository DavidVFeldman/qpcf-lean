import Gamma.StoneFin
import Gamma.Beatty

/-! # The Cantor-set corollary

`A_EP ≅ A_{B√2}` as rings, and neither is isomorphic to `A_{P(ℕ)}`.

* `CantorData`: a compact space with a sequence of clopen sets separating points, in
  which every nonempty clopen set splits into two nonempty clopen sets, is
  homeomorphic to `ℕ → Bool` (`CantorData.homeoCantor`).  The homeomorphism reads
  off the branch of a binary tree of clopen sets which refines, at depth `k + 1`,
  the `k`-th separating set.
* If `B` is countable and atomless (every infinite member contains a member that is
  infinite and co-infinite in it), then `X_B ≃ₜ ℕ → Bool`
  (`nonempty_homeomorph_cantor`).
* `EP` and `BeattyStructure` are countable and atomless.
* If `B` is countable, `X_B` has countably many clopen sets while `X_{P(ℕ)}` has
  uncountably many, so they are not homeomorphic (`not_homeomorph_top`).
-/

namespace QPCF.Gamma

open Topology Set Filter
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## A binary tree of clopen sets -/

/-- Data for the Cantor-space characterization. -/
structure CantorData (X : Type*) [TopologicalSpace X] where
  C : ℕ → Set X
  clopen : ∀ k, IsClopen (C k)
  sep : ∀ x y : X, x ≠ y → ∃ k, x ∈ C k ∧ y ∉ C k
  split : ∀ W : Set X, IsClopen W → W.Nonempty →
    ∃ W' ⊆ W, IsClopen W' ∧ W'.Nonempty ∧ (W \ W').Nonempty

namespace CantorData

variable {X : Type*} [TopologicalSpace X] (D : CantorData X)

/-- A chosen splitting of a nonempty clopen set. -/
noncomputable def splitSet (W : Set X) : Set X :=
  if h : IsClopen W ∧ W.Nonempty then Classical.choose (D.split W h.1 h.2) else ∅

theorem splitSet_subset (W : Set X) : D.splitSet W ⊆ W := by
  unfold splitSet
  split_ifs with h
  · exact (Classical.choose_spec (D.split W h.1 h.2)).1
  · exact Set.empty_subset _

theorem splitSet_spec {W : Set X} (hW : IsClopen W) (hne : W.Nonempty) :
    IsClopen (D.splitSet W) ∧ (D.splitSet W).Nonempty ∧ (W \ D.splitSet W).Nonempty := by
  have h : IsClopen W ∧ W.Nonempty := ⟨hW, hne⟩
  unfold splitSet
  rw [dif_pos h]
  exact (Classical.choose_spec (D.split W h.1 h.2)).2

/-- The left child of `W` at depth `k`. -/
noncomputable def left (k : ℕ) (W : Set X) : Set X :=
  if (W ∩ D.C k).Nonempty ∧ (W \ D.C k).Nonempty then W ∩ D.C k else D.splitSet W

theorem left_subset (k : ℕ) (W : Set X) : D.left k W ⊆ W := by
  unfold left
  split_ifs
  · exact Set.inter_subset_left
  · exact D.splitSet_subset W

theorem left_spec (k : ℕ) {W : Set X} (hW : IsClopen W) (hne : W.Nonempty) :
    IsClopen (D.left k W) ∧ (D.left k W).Nonempty ∧ (W \ D.left k W).Nonempty := by
  unfold left
  split_ifs with h
  · refine ⟨hW.inter (D.clopen k), h.1, ?_⟩
    obtain ⟨x, hx⟩ := h.2
    exact ⟨x, hx.1, fun hx' => hx.2 hx'.2⟩
  · exact D.splitSet_spec hW hne

/-- The node of the tree along the branch `b` at depth `n`. -/
noncomputable def node (D : CantorData X) (b : ℕ → Bool) : ℕ → Set X
  | 0 => Set.univ
  | n + 1 => if b n then D.left n (node D b n) else node D b n \ D.left n (node D b n)

theorem node_succ_subset (b : ℕ → Bool) (n : ℕ) : node D b (n + 1) ⊆ node D b n := by
  rw [node]
  split_ifs
  · exact D.left_subset n _
  · exact Set.diff_subset

theorem node_spec [Nonempty X] (b : ℕ → Bool) (n : ℕ) :
    IsClopen (node D b n) ∧ (node D b n).Nonempty := by
  induction n with
  | zero => exact ⟨isClopen_univ, Set.univ_nonempty⟩
  | succ n ih =>
    obtain ⟨hcl, hlne, hdne⟩ := D.left_spec n ih.1 ih.2
    rw [node]
    split_ifs
    · exact ⟨hcl, hlne⟩
    · exact ⟨ih.1.diff hcl, hdne⟩

theorem node_congr {b b' : ℕ → Bool} (n : ℕ) (h : ∀ i < n, b i = b' i) :
    node D b n = node D b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [node, node, h n (Nat.lt_succ_self n), ih (fun i hi => h i (by omega))]

/-- The path of a point through the tree. -/
noncomputable def path (D : CantorData X) (x : X) : ℕ → Set X
  | 0 => Set.univ
  | n + 1 => if x ∈ D.left n (path D x n) then D.left n (path D x n)
      else path D x n \ D.left n (path D x n)

/-- The branch of a point. -/
noncomputable def code (D : CantorData X) (x : X) (n : ℕ) : Bool :=
  decide (x ∈ D.left n (path D x n))

theorem mem_path (x : X) (n : ℕ) : x ∈ path D x n := by
  induction n with
  | zero => exact Set.mem_univ x
  | succ n ih =>
    rw [path]
    split_ifs with h
    · exact h
    · exact ⟨ih, h⟩

theorem path_eq_node (x : X) (n : ℕ) : path D x n = node D (code D x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path, node, ← ih]
    simp only [code, decide_eq_true_eq]

theorem mem_node_self (x : X) (n : ℕ) : x ∈ node D (code D x) n := by
  rw [← path_eq_node]
  exact mem_path D x n

theorem code_of_mem_node {b : ℕ → Bool} {y : X} (m : ℕ) (hy : y ∈ node D b m) :
    ∀ i < m, code D y i = b i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have hy' : y ∈ node D b m := node_succ_subset D b m hy
    have hpre := ih hy'
    by_cases hlt : i < m
    · exact hpre i hlt
    · have hi' : i = m := by omega
      rw [hi']
      have hP : path D y m = node D b m := by
        rw [path_eq_node]; exact node_congr D m hpre
      rw [node] at hy
      unfold code
      rw [hP]
      cases hb : b m
      · simp [hb] at hy
        simp [hy.2]
      · simp [hb] at hy
        simp [hy]

/-- At depth `k + 1` the nodes do not cut the `k`-th separating set. -/
theorem node_refines (b : ℕ → Bool) (k : ℕ) {x y : X} (hx : x ∈ node D b (k + 1))
    (hy : y ∈ node D b (k + 1)) : x ∈ D.C k ↔ y ∈ D.C k := by
  have hxW : x ∈ node D b k := node_succ_subset D b k hx
  have hyW : y ∈ node D b k := node_succ_subset D b k hy
  rw [node] at hx hy
  unfold left at hx hy
  by_cases hcond : (node D b k ∩ D.C k).Nonempty ∧ (node D b k \ D.C k).Nonempty
  · rw [if_pos hcond] at hx hy
    split_ifs at hx hy with hbk
    · exact ⟨fun _ => hy.2, fun _ => hx.2⟩
    · have hxC : x ∉ D.C k := fun h => hx.2 ⟨hx.1, h⟩
      have hyC : y ∉ D.C k := fun h => hy.2 ⟨hy.1, h⟩
      exact ⟨fun h => absurd h hxC, fun h => absurd h hyC⟩
  · by_cases hWC : (node D b k ∩ D.C k).Nonempty
    · have hdiff : ¬ (node D b k \ D.C k).Nonempty := fun h => hcond ⟨hWC, h⟩
      have hxC : x ∈ D.C k := by
        by_contra h; exact hdiff ⟨x, hxW, h⟩
      have hyC : y ∈ D.C k := by
        by_contra h; exact hdiff ⟨y, hyW, h⟩
      exact ⟨fun _ => hyC, fun _ => hxC⟩
    · have hxC : x ∉ D.C k := fun h => hWC ⟨x, hxW, h⟩
      have hyC : y ∉ D.C k := fun h => hWC ⟨y, hyW, h⟩
      exact ⟨fun h => absurd h hxC, fun h => absurd h hyC⟩

theorem code_injective : Function.Injective (code D) := by
  intro x y hxy
  by_contra hne
  obtain ⟨k, hx, hy⟩ := D.sep x y hne
  have hxn : x ∈ node D (code D x) (k + 1) := mem_node_self D x (k + 1)
  have hyn : y ∈ node D (code D x) (k + 1) := by
    rw [hxy]; exact mem_node_self D y (k + 1)
  exact hy ((node_refines D _ k hxn hyn).mp hx)

theorem code_surjective [CompactSpace X] [Nonempty X] : Function.Surjective (code D) := by
  intro b
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => node D b n) (fun n => node_succ_subset D b n)
    (fun n => (node_spec D b n).2) isCompact_univ (fun n => (node_spec D b n).1.isClosed)
  rw [Set.mem_iInter] at hx
  exact ⟨x, funext fun i => code_of_mem_node D (i + 1) (hx (i + 1)) i (Nat.lt_succ_self i)⟩

theorem code_continuous [Nonempty X] : Continuous (code D) := by
  apply continuous_pi
  intro n
  rw [continuous_iff_continuousAt]
  intro x
  have hev : (fun y => code D y n) =ᶠ[𝓝 x] fun _ => code D x n := by
    filter_upwards [(node_spec D (code D x) (n + 1)).1.isOpen.mem_nhds
      (mem_node_self D x (n + 1))] with y hy
    exact code_of_mem_node D (n + 1) hy n (Nat.lt_succ_self n)
  exact continuousAt_const.congr hev.symm

/-- **Cantor-space characterization.** -/
noncomputable def homeoCantor [CompactSpace X] [Nonempty X] : X ≃ₜ (ℕ → Bool) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (code D) ⟨code_injective D, code_surjective D⟩)
    (code_continuous D)

end CantorData

/-! ## Countable atomless structures -/

/-- `B` is atomless modulo finite sets. -/
def Atomless (B : GoverningStructure) : Prop :=
  ∀ S ∈ B, S.Infinite → ∃ T ∈ B, T ⊆ S ∧ T.Infinite ∧ (S \ T).Infinite

theorem nonempty_homeomorph_cantor (B : GoverningStructure)
    (hcount : {S : Set ℕ | S ∈ B}.Countable) (hatom : Atomless B) :
    Nonempty (gammaRemainder B ≃ₜ (ℕ → Bool)) := by
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨Set.univ, univ_mem B⟩
  have hfB : ∀ n, f n ∈ B := by
    intro n
    have h : f n ∈ {S : Set ℕ | S ∈ B} := by rw [hf]; exact ⟨n, rfl⟩
    exact h
  let D : CantorData (gammaRemainder B) :=
    { C := fun n => basicClopen B ⟨f n, hfB n⟩
      clopen := fun n => basicClopen_isClopen B _
      sep := by
        intro U V hne
        obtain ⟨S, hU, hV⟩ := exists_separating B hne
        have hSr : S.1 ∈ Set.range f := by
          rw [← hf]; exact S.2
        obtain ⟨n, hn⟩ := hSr
        have hS : (⟨f n, hfB n⟩ : BSet B) = S := Subtype.ext hn
        refine ⟨n, ?_, ?_⟩
        · show U.1.Mem ⟨f n, hfB n⟩
          rw [hS]; exact hU
        · show ¬ V.1.Mem ⟨f n, hfB n⟩
          rw [hS]; exact hV
      split := by
        intro W hW hne
        obtain ⟨S, rfl⟩ := isClopen_eq_basicClopen B hW
        obtain ⟨U, hU⟩ := hne
        have hSinf := mem_infinite B U S hU
        obtain ⟨T, hTB, hTS, hTinf, hSTinf⟩ := hatom S.1 S.2 hSinf
        refine ⟨basicClopen B ⟨T, hTB⟩, ?_, basicClopen_isClopen B _, ?_, ?_⟩
        · intro V hV
          exact V.1.superset_mem (S := ⟨T, hTB⟩) (T := S) hTS hV
        · obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B hTB hTinf
          exact ⟨V, hV⟩
        · have hD : S.1 \ T ∈ B := by
            rw [Set.diff_eq]; exact B.inter_mem S.2 (B.compl_mem hTB)
          obtain ⟨V, hV⟩ := exists_free_ultrafilter_containing B hD hSTinf
          refine ⟨V, (V.1.superset_mem (S := ⟨S.1 \ T, hD⟩) (T := S) Set.diff_subset hV :
            V.1.Mem S), ?_⟩
          intro hVT
          have hc : V.1.Mem ⟨Tᶜ, B.compl_mem hTB⟩ :=
            V.1.superset_mem (S := ⟨S.1 \ T, hD⟩) (fun n (hn : n ∈ S.1 \ T) => hn.2) hV
          exact ((V.1.compl_mem_iff_not_mem ⟨T, hTB⟩).mp hc) hVT }
  exact ⟨D.homeoCantor⟩

/-! ## Eventually periodic sets -/

theorem ep_tail (χ : ℕ → Bool) (N p : ℕ) (hp : 0 < p)
    (hper : ∀ n, N ≤ n → χ (n + p) = χ n) :
    ∀ n, N ≤ n → χ n = χ (N + (n - N) % p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < N + p
    · have hm : (n - N) % p = n - N := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      congr 1
      omega
    · have hm : N ≤ n - p := by omega
      have h1 := hper (n - p) hm
      rw [show n - p + p = n by omega] at h1
      rw [h1, ih (n - p) (by omega) hm]
      have h2 : n - N = (n - p - N) + p := by omega
      rw [h2, Nat.add_mod_right]

/-- Decoding a finite description of an eventually periodic set. -/
def decodeEP (c : ℕ × ℕ × List Bool) : Set ℕ :=
  {n | (if n < c.1 + c.2.1 then c.2.2.getD n false
    else c.2.2.getD (c.1 + (n - c.1) % c.2.1) false) = true}

theorem getD_map_range (χ : ℕ → Bool) {m n : ℕ} (h : n < m) :
    ((List.range m).map χ).getD n false = χ n := by
  simp [h]

theorem ep_mem_range_decode {S : Set ℕ} (hS : EventuallyPeriodic S) :
    S ∈ Set.range decodeEP := by
  obtain ⟨χ, hχ, N, p, hp, hper⟩ := hS
  refine ⟨(N, p, (List.range (N + p)).map χ), ?_⟩
  rw [hχ]
  ext n
  simp only [decodeEP, Set.mem_setOf_eq]
  split_ifs with h
  · rw [getD_map_range χ h]
  · have hlt : N + (n - N) % p < N + p := by
      have := Nat.mod_lt (n - N) hp; omega
    rw [getD_map_range χ hlt, ← ep_tail χ N p hp hper n (by omega)]

theorem countable_eventuallyPeriodic : {S : Set ℕ | EventuallyPeriodic S}.Countable :=
  (Set.countable_range decodeEP).mono (fun _ hS => ep_mem_range_decode hS)

theorem countable_EP : {S : Set ℕ | S ∈ EP}.Countable := countable_eventuallyPeriodic

theorem atomless_EP : Atomless EP := by
  intro S hS hinf
  have hS0 : EventuallyPeriodic S := hS
  obtain ⟨χ, hχ, N, p, hp, hper⟩ := hS0
  obtain ⟨r, hrS, hNr⟩ := hinf.exists_gt N
  have hχr : χ r = true := by
    rw [hχ] at hrS; exact hrS
  have hshift : ∀ k, χ (r + p * k) = χ r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r + p * (k + 1) = r + p * k + p by ring,
        hper _ (Nat.le_add_right_of_le hNr.le), ih]
  have hmemS : ∀ k, r + p * k ∈ S := by
    intro k
    rw [hχ]
    show χ (r + p * k) = true
    rw [hshift k, hχr]
  let A : Set ℕ := {n | N ≤ n ∧ n % (2 * p) = r % (2 * p)}
  have hA : EventuallyPeriodic A := by
    refine ⟨fun n => decide (N ≤ n ∧ n % (2 * p) = r % (2 * p)), ?_, N, 2 * p, by omega, ?_⟩
    · ext n; simp [A]
    · intro n hn
      show decide (N ≤ n + 2 * p ∧ (n + 2 * p) % (2 * p) = r % (2 * p)) =
        decide (N ≤ n ∧ n % (2 * p) = r % (2 * p))
      rw [Nat.add_mod_right]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨_, h2⟩; exact ⟨hn, h2⟩
      · rintro ⟨_, h2⟩; exact ⟨by omega, h2⟩
  refine ⟨S ∩ A, eventuallyPeriodic_inter hS hA, Set.inter_subset_left, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => r + 2 * p * k) ?_ ?_
    · intro a b hab
      have h1 : 2 * p * a = 2 * p * b := Nat.add_left_cancel hab
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · have := hmemS (2 * k)
        rwa [show r + p * (2 * k) = r + 2 * p * k by ring] at this
      · exact Nat.le_add_right_of_le hNr.le
      · exact Nat.add_mul_mod_self_left r (2 * p) k
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => r + p + 2 * p * k) ?_ ?_
    · intro a b hab
      have h1 : 2 * p * a = 2 * p * b := Nat.add_left_cancel hab
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    · intro k
      refine ⟨?_, ?_⟩
      · have := hmemS (2 * k + 1)
        rwa [show r + p * (2 * k + 1) = r + p + 2 * p * k by ring] at this
      · rintro ⟨_, _, hmod⟩
        have hmod' : (r + p + 2 * p * k) % (2 * p) = r % (2 * p) := hmod
        rw [Nat.add_mul_mod_self_left] at hmod'
        have h1 : (r + p) % (2 * p) = (r + 0) % (2 * p) := by simpa using hmod'
        have h2 : p ≡ 0 [MOD 2 * p] := Nat.ModEq.add_left_cancel' r h1
        unfold Nat.ModEq at h2
        rw [Nat.mod_eq_of_lt (by omega : p < 2 * p), Nat.zero_mod] at h2
        omega

/-! ## The Beatty structure -/

/-- The sets of the Beatty structure built in `k` Boolean steps. -/
def beattyLevel : ℕ → Set (Set ℕ)
  | 0 => Set.range (fun q : ℚ × ℚ =>
      {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (q.1 : ℝ) (q.2 : ℝ)}) ∪
      {S | EventuallyPeriodic S}
  | k + 1 => beattyLevel k ∪ (compl '' beattyLevel k) ∪
      Set.image2 (· ∪ ·) (beattyLevel k) (beattyLevel k) ∪
      Set.image2 (· ∩ ·) (beattyLevel k) (beattyLevel k)

theorem beattyLevel_countable (k : ℕ) : (beattyLevel k).Countable := by
  induction k with
  | zero => exact (Set.countable_range _).union countable_eventuallyPeriodic
  | succ k ih =>
    show (beattyLevel k ∪ (compl '' beattyLevel k) ∪
      Set.image2 (· ∪ ·) (beattyLevel k) (beattyLevel k) ∪
      Set.image2 (· ∩ ·) (beattyLevel k) (beattyLevel k)).Countable
    exact ((ih.union (ih.image _)).union (ih.image2 ih _)).union (ih.image2 ih _)

theorem beattyLevel_mono : Monotone beattyLevel :=
  monotone_nat_of_le_succ fun k => fun _ hx => Or.inl (Or.inl (Or.inl hx))

theorem exists_beattyLevel {S : Set ℕ} (h : BeattyCarrier S) : ∃ k, S ∈ beattyLevel k := by
  induction h with
  | sturmian a b => exact ⟨0, Or.inl ⟨(a, b), rfl⟩⟩
  | ep h => exact ⟨0, Or.inr h⟩
  | compl _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inl (Or.inl (Or.inr ⟨_, hk, rfl⟩))⟩
  | union _ _ ihS ihT =>
    obtain ⟨i, hi⟩ := ihS
    obtain ⟨j, hj⟩ := ihT
    exact ⟨max i j + 1, Or.inl (Or.inr ⟨_, beattyLevel_mono (le_max_left i j) hi,
      _, beattyLevel_mono (le_max_right i j) hj, rfl⟩)⟩
  | inter _ _ ihS ihT =>
    obtain ⟨i, hi⟩ := ihS
    obtain ⟨j, hj⟩ := ihT
    exact ⟨max i j + 1, Or.inr ⟨_, beattyLevel_mono (le_max_left i j) hi,
      _, beattyLevel_mono (le_max_right i j) hj, rfl⟩⟩

theorem countable_Beatty : {S : Set ℕ | S ∈ BeattyStructure}.Countable :=
  (Set.countable_iUnion beattyLevel_countable).mono
    (fun _ hS => Set.mem_iUnion.mpr (exists_beattyLevel hS))

/-- A cell with bounded gaps is infinite. -/
theorem infinite_of_boundedGaps (A : Set ℕ) (G : ℕ)
    (hG : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k ≤ m + G ∧ k ∈ A) : A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨k, hk1, _, hk3⟩ := hG (m + 1)
  exact ⟨k, hk3, by omega⟩

theorem atomless_Beatty : Atomless BeattyStructure := by
  intro S hS hinf
  obtain ⟨cells, F, hIFIU, hagree⟩ := beatty_normal_form hS
  have hcu_inf : (cellsUnion cells).Infinite := by
    have hsub : S \ (F : Set ℕ) ⊆ cellsUnion cells := by
      intro n hn
      exact (hagree n hn.2).mp hn.1
    exact (hinf.diff F.finite_toSet).mono hsub
  obtain ⟨c, hc_mem, hc_inf⟩ := exists_infinite_cell cells hcu_inf
  obtain ⟨a, cc, dd, ha, hcc0, hccdd, hdd1, hsub⟩ :=
    cellSet_infinite_structure c (hIFIU c hc_mem) hc_inf
  have hclass : {n : ℕ | cellCong c.1 n} = {n : ℕ | n ≡ a [MOD Density.congModulus c.1]} :=
    Density.nat_multiCong_eq_class c.1 a ha
  have hL : 0 < Density.congModulus c.1 := by
    rcases Nat.eq_zero_or_pos (Density.congModulus c.1) with hL0 | hLpos
    · exfalso
      have hsub' : cellSet c ⊆ {a} := by
        intro n hn
        have h1 : n ∈ {n : ℕ | cellCong c.1 n} := hn.1
        rw [hclass] at h1
        have h2 : n ≡ a [MOD Density.congModulus c.1] := h1
        rw [hL0] at h2
        have : n = a := by simpa [Nat.ModEq, Nat.mod_zero] using h2
        simpa using this
      exact hc_inf (Set.Finite.subset (Set.finite_singleton a) hsub')
    · exact hLpos
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn hccdd
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn hq1b
  let Stu : Set ℕ := {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (q1 : ℝ) (q2 : ℝ)}
  have hStu : BeattyCarrier Stu := BeattyCarrier.sturmian q1 q2
  -- the two sub-cells
  let c1 : Cell := (c.1, Set.Ioo (q1 : ℝ) (q2 : ℝ))
  let c2 : Cell := (c.1, Set.Ioo (q2 : ℝ) dd)
  have hc1 : ∀ n ∈ cellSet c1, n ∈ cellSet c := by
    intro n hn
    exact ⟨hn.1, hsub ⟨by linarith [hn.2.1], by linarith [hn.2.2]⟩⟩
  have hc2 : ∀ n ∈ cellSet c2, n ∈ cellSet c := by
    intro n hn
    exact ⟨hn.1, hsub ⟨by linarith [hn.2.1], hn.2.2⟩⟩
  obtain ⟨G1, hG1⟩ := cell_bounded_gaps c1 a q1 q2 ha hL (by exact_mod_cast hq2a)
    (by linarith) (by linarith) subset_rfl
  obtain ⟨G2, hG2⟩ := cell_bounded_gaps c2 a q2 dd ha hL hq2b (by linarith) hdd1 subset_rfl
  have hinf1 := infinite_of_boundedGaps _ G1 hG1
  have hinf2 := infinite_of_boundedGaps _ G2 hG2
  have hSc : ∀ n, n ∉ F → n ∈ cellSet c → n ∈ S := fun n hnF hn =>
    (hagree n hnF).mpr (mem_cellsUnion.mpr ⟨c, hc_mem, hn⟩)
  refine ⟨S ∩ Stu, BeattyCarrier.inter hS hStu, Set.inter_subset_left, ?_, ?_⟩
  · refine (hinf1.diff F.finite_toSet).mono ?_
    intro n hn
    have hnF : n ∉ F := by simpa using hn.2
    refine ⟨hSc n hnF (hc1 n hn.1), ?_⟩
    exact ⟨hn.1.2.1.le, hn.1.2.2⟩
  · refine (hinf2.diff F.finite_toSet).mono ?_
    intro n hn
    have hnF : n ∉ F := by simpa using hn.2
    refine ⟨hSc n hnF (hc2 n hn.1), ?_⟩
    rintro ⟨_, hT⟩
    have h1 : (Int.fract ((n : ℝ) * Real.sqrt 2)) < q2 := hT.2
    have h2 : (q2 : ℝ) < Int.fract ((n : ℝ) * Real.sqrt 2) := hn.1.2.1
    linarith

/-! ## The power set is too large -/

theorem not_homeomorph_top (B : GoverningStructure) (hcount : {S : Set ℕ | S ∈ B}.Countable) :
    ¬ Nonempty (gammaRemainder B ≃ₜ gammaRemainder (⊤ : GoverningStructure)) := by
  rintro ⟨h⟩
  -- clopen sets of `X_B` are countably many
  let g : Set ℕ → Set (gammaRemainder B) :=
    fun S => if hS : S ∈ B then basicClopen B ⟨S, hS⟩ else ∅
  have hKB : {s : Set (gammaRemainder B) | IsClopen s}.Countable := by
    refine (hcount.image g).mono ?_
    intro s hs
    obtain ⟨S, rfl⟩ := isClopen_eq_basicClopen B hs
    refine ⟨S.1, S.2, ?_⟩
    show g S.1 = basicClopen B S
    unfold g
    rw [dif_pos S.2]
  -- hence those of `X_{P(ℕ)}`
  have hKT : {s : Set (gammaRemainder (⊤ : GoverningStructure)) | IsClopen s}.Countable := by
    refine (hKB.image (fun t => h.symm ⁻¹' t)).mono ?_
    intro s hs
    refine ⟨h ⁻¹' s, hs.preimage h.continuous, ?_⟩
    ext x
    simp
  -- the map `S ↦ Ŝ` on all of `P(ℕ)`
  let F : Set ℕ → Set (gammaRemainder (⊤ : GoverningStructure)) :=
    fun S => basicClopen ⊤ ⟨S, mem_top S⟩
  have hfin : {D : Set ℕ | D.Finite}.Countable :=
    (Set.countable_setOf_finite_subset Set.countable_univ).mono
      (fun (D : Set ℕ) (hD : D ∈ {D : Set ℕ | D.Finite}) =>
        (⟨hD, Set.subset_univ D⟩ : D.Finite ∧ D ⊆ Set.univ))
  have hfiber : ∀ W, {S : Set ℕ | F S = W}.Countable := by
    intro W
    rcases Set.eq_empty_or_nonempty {S : Set ℕ | F S = W} with he | ⟨S0, hS0⟩
    · rw [he]; exact Set.countable_empty
    · refine (hfin.image (fun D => symmDiff S0 D)).mono ?_
      intro S hS
      have hEq : F S0 = F S := (hS0 : F S0 = W).trans (hS : F S = W).symm
      have hsd : (symmDiff S0 S).Finite := (basicClopen_eq_iff ⊤ _ _).mp hEq
      exact ⟨symmDiff S0 S, hsd, symmDiff_symmDiff_cancel_left S0 S⟩
  have huniv : (Set.univ : Set (Set ℕ)).Countable := by
    refine (hKT.biUnion fun W _ => hfiber W).mono ?_
    intro S _
    exact Set.mem_biUnion (x := F S) (basicClopen_isClopen ⊤ _) (show F S = F S from rfl)
  haveI : Countable (Set ℕ) := Set.countable_univ_iff.mp huniv
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

/-! ## The corollary -/

/-- **`A_EP ≅ A_{B√2}`.** -/
theorem quotientRingEquiv_EP_Beatty :
    Nonempty ((SGammaSubring EP ⧸ RingHom.ker (SGammaPhi EP)) ≃+*
      (SGammaSubring BeattyStructure ⧸ RingHom.ker (SGammaPhi BeattyStructure))) := by
  obtain ⟨h1⟩ := nonempty_homeomorph_cantor EP countable_EP atomless_EP
  obtain ⟨h2⟩ := nonempty_homeomorph_cantor BeattyStructure countable_Beatty atomless_Beatty
  exact (nonempty_quotientRingEquiv_iff EP BeattyStructure).mpr ⟨h1.trans h2.symm⟩

/-- **`A_EP ≇ A_{P(ℕ)}`.** -/
theorem not_quotientRingEquiv_EP_top :
    ¬ Nonempty ((SGammaSubring EP ⧸ RingHom.ker (SGammaPhi EP)) ≃+*
      (SGammaSubring (⊤ : GoverningStructure) ⧸
        RingHom.ker (SGammaPhi (⊤ : GoverningStructure)))) := fun h =>
  not_homeomorph_top EP countable_EP ((nonempty_quotientRingEquiv_iff EP ⊤).mp h)

/-- **`A_{B√2} ≇ A_{P(ℕ)}`.** -/
theorem not_quotientRingEquiv_Beatty_top :
    ¬ Nonempty ((SGammaSubring BeattyStructure ⧸ RingHom.ker (SGammaPhi BeattyStructure)) ≃+*
      (SGammaSubring (⊤ : GoverningStructure) ⧸
        RingHom.ker (SGammaPhi (⊤ : GoverningStructure)))) := fun h =>
  not_homeomorph_top BeattyStructure countable_Beatty
    ((nonempty_quotientRingEquiv_iff BeattyStructure ⊤).mp h)

end QPCF.Gamma
