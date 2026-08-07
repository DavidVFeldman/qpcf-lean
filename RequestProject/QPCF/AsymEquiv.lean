import Mathlib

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