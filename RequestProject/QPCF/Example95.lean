import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.ContinuousMapGauss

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
