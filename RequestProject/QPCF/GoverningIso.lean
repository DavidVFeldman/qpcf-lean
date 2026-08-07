import Mathlib
import RequestProject.QPCF.Governing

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
