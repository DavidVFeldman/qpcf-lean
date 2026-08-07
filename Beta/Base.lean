import Mathlib

/-!
# The Stone–Čech base: order audit and corrected free ultrafilters

The design document writes `cofinite ≤ U`.  Mathlib's filter order is the reverse
of the intended containment of collections of large sets: that condition is
inconsistent for an ultrafilter on `ℕ`.  The intended condition, saying that every
cofinite set belongs to `U`, is `U ≤ cofinite`.
-/

namespace QPCF.Beta

open Filter

set_option autoImplicit false

/-- The condition printed in the design document.  It is inconsistent in Mathlib's
filter order; see `documentedFree_empty`. -/
def DocumentedFree (U : Ultrafilter ℕ) : Prop :=
  Filter.cofinite ≤ (U : Filter ℕ)

private def evenSet : Set ℕ := {n | n % 2 = 0}

private lemma evenSet_infinite : evenSet.Infinite := by
  exact Set.infinite_of_forall_exists_gt fun n => ⟨ 2 * n + 2, by norm_num [ evenSet ], by linarith ⟩

private lemma evenSet_compl_infinite : evenSetᶜ.Infinite := by
  exact Set.infinite_of_forall_exists_gt fun n => ⟨ 2 * n + 1, by simp +decide [ evenSet ], by linarith ⟩

/-
**Order-direction refutation.** No ultrafilter satisfies the condition
`cofinite ≤ U` appearing in the design document.
-/
theorem documentedFree_empty (U : Ultrafilter ℕ) : ¬ DocumentedFree U := by
  intro h
  have h_evenSet : evenSetᶜ ∈ U := by
    have := U.mem_or_compl_mem evenSet;
    cases' this with h_evenSet h_evenSet_compl;
    · have := @h evenSet; simp_all +decide [ DocumentedFree ] ;
      exact absurd this ( evenSet_compl_infinite );
    · assumption;
  have h_evenSet_cofinite : Set.Finite (evenSetᶜ)ᶜ := by
    exact Filter.mem_cofinite.mp (h h_evenSet)
  exact evenSet_infinite ( h_evenSet_cofinite.subset fun x hx => by simpa using hx )

/-- The remainder specified literally by the design document. -/
abbrev DocumentedRemainder := {U : Ultrafilter ℕ // DocumentedFree U}

/-- The literally specified remainder is empty. -/
theorem documentedRemainder_isEmpty : IsEmpty DocumentedRemainder := by
  constructor
  intro U
  exact documentedFree_empty U.1 U.2

/-- The corrected free-ultrafilter predicate: every cofinite set belongs to `U`. -/
def IsFree (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite

/-- The Stone–Čech remainder, using the corrected Mathlib filter order. -/
abbrev Remainder := {U : Ultrafilter ℕ // IsFree U}

/-- Anti-vacuity guard: the cofinite filter extends to a free ultrafilter. -/
noncomputable instance : Nonempty Remainder :=
  ⟨⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩⟩

/-
A natural-number ultrafilter is free exactly when it is not concentrated at
any point.
-/
theorem isFree_iff_ne_pure (U : Ultrafilter ℕ) :
    IsFree U ↔ ∀ n : ℕ, U ≠ pure n := by
  constructor;
  · intro hU n hn; have := hU; simp_all +decide [ IsFree ] ;
    exact absurd ( @hU ( { n }ᶜ ) ) ( by simp +decide );
  · cases' Ultrafilter.le_cofinite_or_eq_pure U with h' h' ; aesop;
    grind

/-
A free ultrafilter contains no finite set.
-/
theorem finite_not_mem (U : Remainder) {S : Set ℕ} (hS : S.Finite) :
    S ∉ (U.1 : Filter ℕ) := by
  intro h;
  -- Since $S$ is finite, its complement $S^c$ is cofinite.
  have h_compl : Sᶜ ∈ (Filter.cofinite : Filter ℕ) := by
    aesop;
  exact absurd ( Filter.inter_mem h ( U.2 h_compl ) ) ( by aesop )

/-
Every member of a free ultrafilter is infinite.
-/
theorem mem_infinite (U : Remainder) {S : Set ℕ}
    (hS : S ∈ (U.1 : Filter ℕ)) : S.Infinite := by
  by_contra h_contra; exact (finite_not_mem U (Set.not_infinite.mp h_contra)) hS;

/-
A free ultrafilter selects exactly one piece of a finite pairwise-disjoint
partition whose union is cofinite.
-/
theorem existsUnique_mem_finitePartition (U : Remainder) {ι : Type*}
    (s : Finset ι) (A : ι → Set ℕ)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) A)
    (hcover : (⋃ i ∈ s, A i) ∈ Filter.cofinite) :
    ∃! i : ι, i ∈ s ∧ A i ∈ (U.1 : Filter ℕ) := by
  obtain ⟨i, hi⟩ : ∃ i ∈ s, A i ∈ U.val := by
    contrapose! hcover; simp_all +decide [ Set.PairwiseDisjoint ] ;
    -- By definition of $U$, each $A_i$ is not in $U$, so their complements are in $U$.
    have h_compl : ∀ i ∈ s, (A i)ᶜ ∈ U.val := by
      exact fun i hi => by simpa using U.1.compl_mem_iff_notMem.mpr ( hcover i hi ) ;
    exact mem_infinite U ( Filter.biInter_mem s.finite_toSet |>.2 h_compl );
  refine' ⟨ i, hi, fun j hj => _ ⟩;
  exact Classical.not_not.1 fun hji => Set.disjoint_iff.1 ( hdisj hj.1 hi.1 hji ) |> fun h => by have := U.1.inter_mem hj.2 hi.2; aesop;

end QPCF.Beta