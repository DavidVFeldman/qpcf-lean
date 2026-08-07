import Mathlib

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