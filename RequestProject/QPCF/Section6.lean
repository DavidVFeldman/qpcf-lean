import Mathlib
import RequestProject.QPCF.Lemma52
import RequestProject.QPCF.GoverningGeneral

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
