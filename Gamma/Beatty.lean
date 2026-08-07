import Gamma.Instances
import Gamma.BeattyNF
import Beta.Regressions
import Mathlib

/-! # γ₅: the Beatty instance and the strict chain

This file realizes §5 of the design: the Beatty governing structure
`BeattyStructure` (the Boolean closure of the Sturmian sets of `√2` together
with the eventually periodic sets), the two strict separators, and the closing
`strict_chain`.
-/

namespace QPCF.Gamma

open Filter Topology Set
open scoped LaurentSeries BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Item 1 — the Beatty structure -/

/-- The inductive Boolean closure of the Sturmian sets of `√2`
(`{n | Int.fract (n·√2) ∈ Ico a b}` for rational endpoints `a b`) together
with the eventually periodic sets. -/
inductive BeattyCarrier : Set ℕ → Prop
  | sturmian (a b : ℚ) :
      BeattyCarrier {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (a : ℝ) (b : ℝ)}
  | ep {S : Set ℕ} (h : EventuallyPeriodic S) : BeattyCarrier S
  | compl {S : Set ℕ} (h : BeattyCarrier S) : BeattyCarrier Sᶜ
  | union {S T : Set ℕ} (hS : BeattyCarrier S) (hT : BeattyCarrier T) :
      BeattyCarrier (S ∪ T)
  | inter {S T : Set ℕ} (hS : BeattyCarrier S) (hT : BeattyCarrier T) :
      BeattyCarrier (S ∩ T)

/-- The Beatty governing structure. The governing-structure axioms hold by
construction: `EP ⊆` by the base case `ep`, Boolean closure by the inductive
cases. -/
def BeattyStructure : GoverningStructure where
  carrier := {S | BeattyCarrier S}
  eventuallyPeriodic_mem := fun h => BeattyCarrier.ep h
  compl_mem := fun h => BeattyCarrier.compl h
  union_mem := fun hS hT => BeattyCarrier.union hS hT
  inter_mem := fun hS hT => BeattyCarrier.inter hS hT

@[simp] theorem mem_BeattyStructure {S : Set ℕ} :
    S ∈ BeattyStructure ↔ BeattyCarrier S := Iff.rfl

/-- `EP ⊆ BeattyStructure`. -/
theorem EP_le_BeattyStructure : ∀ S, S ∈ EP → S ∈ BeattyStructure :=
  fun _ h => BeattyCarrier.ep h

/-- `BeattyStructure ⊆ ⊤`. -/
theorem BeattyStructure_le_top : ∀ S, S ∈ BeattyStructure → S ∈ (⊤ : GoverningStructure) :=
  fun S _ => mem_top S

/-- Chain inclusion (lower), for free by monotonicity. -/
theorem SGamma_EP_subset_Beatty : SGamma EP ⊆ SGamma BeattyStructure :=
  SGamma_mono EP_le_BeattyStructure

/-- Chain inclusion (upper), for free by monotonicity. -/
theorem SGamma_Beatty_subset_top : SGamma BeattyStructure ⊆ SGamma (⊤ : GoverningStructure) :=
  SGamma_mono BeattyStructure_le_top

/-- The Beatty-level isomorphism: `theorem_gamma` instantiated at
`BeattyStructure`. This is the instance corollary of the axiom check. -/
noncomputable def beatty_isomorphism :
    (SGammaSubring BeattyStructure ⧸ RingHom.ker (SGammaPhi BeattyStructure)) ≃+*
      C(gammaRemainder BeattyStructure, ℚ⸨X⸩) :=
  theorem_gamma BeattyStructure

/-! ## The Beatty separator and its underlying Sturmian set -/

open Classical in
/-- The base Sturmian set `B = {n | Int.fract (n·√2) < 1/2}`. -/
noncomputable def beattyB : Set ℕ :=
  {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (0 : ℝ) (1 / 2)}

theorem beattyB_mem_BeattyStructure : beattyB ∈ BeattyStructure := by
  have : beattyB = {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2)
      ∈ Set.Ico ((0 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)} := by
    simp [beattyB]
  rw [mem_BeattyStructure, this]
  exact BeattyCarrier.sturmian 0 (1 / 2)

open Classical in
/-- The lower separator sequence: `2/n` on the Sturmian set `B`, else `1/n`. -/
noncomputable def beattySeparator (n : ℕ) : ℝ :=
  if n ∈ beattyB then 2 / n else 1 / n

/-! ## Item 2 — the lower separator: `SGamma EP ⊊ SGamma BeattyStructure` -/

/-- Membership of the lower separator in `SGamma BeattyStructure`: the R4 pattern.
`B` is a generator, every free `BeattyStructure`-ultrafilter decides it, and the
arm on `B` (with value `2/X` or `1/X`) has error zero. -/
theorem beattySeparator_mem_SGamma_Beatty :
    beattySeparator ∈ SGamma BeattyStructure := by
  classical
  intro U
  by_cases hU : U.1.Mem ⟨beattyB, beattyB_mem_BeattyStructure⟩
  · -- On `B` the separator is exactly `2/X`.
    refine Or.inl ⟨Polynomial.C 2, Polynomial.X, by norm_num, fun k => ?_⟩
    refine ⟨⟨beattyB, beattyB_mem_BeattyStructure⟩, hU, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn hmem
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hval : beattySeparator n = 2 / (n : ℝ) := by simp [beattySeparator, hmem]
    refine ⟨by simp only [Polynomial.eval_X]; exact_mod_cast Nat.one_le_iff_ne_zero.mp hn, ?_⟩
    have hPQ : (((Polynomial.C 2).eval (n : ℚ) : ℚ) : ℝ) / (((Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
        = 2 / (n : ℝ) := by
      simp only [Polynomial.eval_C, Polynomial.eval_X]; push_cast; ring
    rw [hval, hPQ, sub_self, abs_zero]
    positivity
  · -- Off `B` the separator is exactly `1/X`.
    have hUc : U.1.Mem ⟨beattyBᶜ, BeattyStructure.compl_mem beattyB_mem_BeattyStructure⟩ :=
      (U.1.compl_mem_iff_not_mem ⟨beattyB, beattyB_mem_BeattyStructure⟩).mpr hU
    refine Or.inl ⟨Polynomial.C 1, Polynomial.X, by norm_num, fun k => ?_⟩
    refine ⟨⟨beattyBᶜ, BeattyStructure.compl_mem beattyB_mem_BeattyStructure⟩, hUc, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn hmem
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmem' : n ∉ beattyB := hmem
    have hval : beattySeparator n = 1 / (n : ℝ) := by simp [beattySeparator, hmem']
    refine ⟨by simp only [Polynomial.eval_X]; exact_mod_cast Nat.one_le_iff_ne_zero.mp hn, ?_⟩
    have hPQ : (((Polynomial.C 1).eval (n : ℚ) : ℚ) : ℝ) / (((Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
        = 1 / (n : ℝ) := by
      simp only [Polynomial.eval_C, Polynomial.eval_X]; push_cast; ring
    rw [hval, hPQ, sub_self, abs_zero]
    positivity

/-- The `ℕ`-orbit of an irrational rotation on the unit circle is dense. Obtained
from the `ℤ`-orbit density (`AddCircle.denseRange_zsmul_coe_iff`) by passing from
the subgroup closure to the submonoid closure
(`dense_addSubmonoidClosure_iff_addSubgroupClosure`, valid in a compact group). -/
theorem nat_orbit_dense (β : ℝ) (hβ : Irrational β) :
    DenseRange (fun j : ℕ => (j • (β : AddCircle (1 : ℝ)))) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hz : DenseRange (fun k : ℤ => k • (β : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]; simpa using hβ
  have hsub : Dense (↑(AddSubgroup.closure {(β : AddCircle (1 : ℝ))}) : Set (AddCircle (1 : ℝ))) := by
    have hrz : (Set.range fun k : ℤ => k • (β : AddCircle (1 : ℝ)))
        = (↑(AddSubgroup.zmultiples (β : AddCircle (1 : ℝ))) : Set (AddCircle (1 : ℝ))) := by
      ext x; simp [AddSubgroup.mem_zmultiples_iff, eq_comm]
    rw [← AddSubgroup.zmultiples_eq_closure, ← hrz]; exact hz
  have hmon : Dense (↑(AddSubmonoid.closure {(β : AddCircle (1 : ℝ))}) : Set (AddCircle (1 : ℝ))) :=
    dense_addSubmonoidClosure_iff_addSubgroupClosure.mpr hsub
  have hrange : (Set.range fun j : ℕ => (j • (β : AddCircle (1 : ℝ))))
      = (↑(AddSubmonoid.closure {(β : AddCircle (1 : ℝ))}) : Set (AddCircle (1 : ℝ))) := by
    ext x; simp [AddSubmonoid.mem_closure_singleton, eq_comm]
  rw [DenseRange, hrange]; exact hmon

/-- The forward orbit `{fract (x₀ + j·β)}_{j ≥ N}` of an irrational rotation meets
every subinterval `(c, d) ⊆ [0,1]`. This is `nat_orbit_dense` translated by `x₀`
(a homeomorphism) and read back through `Int.fract`. -/
theorem forward_orbit_dense (β : ℝ) (hβ : Irrational β) (x₀ c d : ℝ)
    (hcd : c < d) (hc : 0 ≤ c) (hd : d ≤ 1) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ Int.fract (x₀ + j * β) ∈ Set.Ioo c d := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set y₀ : ℝ := x₀ + (N : ℝ) * β with hy₀
  have hdense : DenseRange (fun j : ℕ => ((y₀ + (j : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) := by
    have h1 : DenseRange (fun j : ℕ => (y₀ : AddCircle (1 : ℝ)) + j • (β : AddCircle (1 : ℝ))) :=
      ((Homeomorph.addLeft (y₀ : AddCircle (1 : ℝ))).surjective.denseRange).comp
        (nat_orbit_dense β hβ) (Homeomorph.addLeft _).continuous
    have heq : (fun j : ℕ => ((y₀ + (j : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
             = (fun j : ℕ => (y₀ : AddCircle (1 : ℝ)) + j • (β : AddCircle (1 : ℝ))) := by
      funext j
      rw [AddCircle.coe_add]; congr 1
      rw [← nsmul_eq_mul]; exact map_nsmul (QuotientAddGroup.mk' _) j β
    rw [heq]; exact h1
  set V : Set (AddCircle (1 : ℝ)) := (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' (Set.Ioo c d) with hV
  have hVopen : IsOpen V := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo
  have hVne : V.Nonempty := ⟨_, ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  obtain ⟨j, hj⟩ := hdense.exists_mem_open hVopen hVne
  obtain ⟨y, hyIoo, hyeq⟩ := hj
  refine ⟨N + j, by omega, ?_⟩
  have hcast : (x₀ + ((N + j : ℕ) : ℝ) * β) = y₀ + (j : ℝ) * β := by push_cast [hy₀]; ring
  rw [hcast]
  have hcirc : ((Int.fract (y₀ + (j : ℝ) * β) : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_fract]; exact hyeq.symm
  have hy01 : y ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨le_of_lt (lt_of_le_of_lt hc hyIoo.1), by have := hyIoo.2; linarith⟩
  have hf01 : Int.fract (y₀ + (j : ℝ) * β) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg _, by have := Int.fract_lt_one (y₀ + (j : ℝ) * β); linarith⟩
  have hyf : Int.fract (y₀ + (j : ℝ) * β) = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hf01 hy01).mp hcirc
  rw [hyf]; exact hyIoo

/-- The analytic core (irrational-rotation density): in every residue class mod
`D`, both `B` and its complement occur with unbounded index, because
`{(r+kD)√2}_k` is the orbit of rotation by the irrational `D√2`, dense in the
circle. -/
theorem beattyB_frequently_in_class (D r : ℕ) (hD : 0 < D) :
    (∃ᶠ n in atTop, n % D = r % D ∧ Int.fract ((n : ℝ) * Real.sqrt 2) < 1 / 2) ∧
    (∃ᶠ n in atTop, n % D = r % D ∧ 1 / 2 ≤ Int.fract ((n : ℝ) * Real.sqrt 2)) := by
  have hβ : Irrational ((D : ℝ) * Real.sqrt 2) := irrational_sqrt_two.natCast_mul (by omega)
  have hjmul : ∀ j : ℕ, j ≤ j * D := fun j => Nat.le_mul_of_pos_right j hD
  constructor
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hjN, hj⟩ := forward_orbit_dense ((D : ℝ) * Real.sqrt 2) hβ ((r : ℝ) * Real.sqrt 2)
      0 (1 / 2) (by norm_num) (le_refl 0) (by norm_num) N
    refine ⟨r + j * D, by have := hjmul j; omega, by simp [Nat.add_mul_mod_self_right], ?_⟩
    have hcast : ((r + j * D : ℕ) : ℝ) * Real.sqrt 2
        = (r : ℝ) * Real.sqrt 2 + (j : ℝ) * ((D : ℝ) * Real.sqrt 2) := by push_cast; ring
    rw [hcast]; exact hj.2
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hjN, hj⟩ := forward_orbit_dense ((D : ℝ) * Real.sqrt 2) hβ ((r : ℝ) * Real.sqrt 2)
      (1 / 2) 1 (by norm_num) (by norm_num) (le_refl 1) N
    refine ⟨r + j * D, by have := hjmul j; omega, by simp [Nat.add_mul_mod_self_right], ?_⟩
    have hcast : ((r + j * D : ℕ) : ℝ) * Real.sqrt 2
        = (r : ℝ) * Real.sqrt 2 + (j : ℝ) * ((D : ℝ) * Real.sqrt 2) := by push_cast; ring
    rw [hcast]; exact le_of_lt hj.1

/-- Membership in a factorial thread class through `ofNat c` is a residue
condition mod `S!`. -/
theorem mem_threadClass_ofNat_iff (c S n : ℕ) :
    n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat c) S ↔ n % S.factorial = c % S.factorial := by
  unfold QPCF.ThreadClass
  simp only [Set.mem_setOf_eq, QPCF.ZHat.proj_ofNat]
  rw [ZMod.natCast_eq_natCast_iff]; rfl

/-- The Sturmian set `B` is exactly `{n | fract (n√2) < 1/2}`. -/
theorem beattyB_iff_fract (n : ℕ) : n ∈ beattyB ↔ Int.fract ((n : ℝ) * Real.sqrt 2) < 1 / 2 := by
  simp only [beattyB, Set.mem_setOf_eq, Set.mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨Int.fract_nonneg _, h⟩⟩

/-- `B` occurs with unbounded index in every factorial thread class through `1`. -/
theorem beatty_freq_thread_inB (M : ℕ) :
    ∃ᶠ n in atTop, n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧ n ∈ beattyB := by
  have hD : 0 < M.factorial := Nat.factorial_pos M
  refine ((beattyB_frequently_in_class M.factorial 1 hD).1).mono ?_
  rintro n ⟨hmod, hfract⟩
  exact ⟨(mem_threadClass_ofNat_iff 1 M n).mpr hmod, (beattyB_iff_fract n).mpr hfract⟩

/-- The complement of `B` occurs with unbounded index in every factorial thread
class through `1`. -/
theorem beatty_freq_thread_notB (M : ℕ) :
    ∃ᶠ n in atTop, n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧ n ∉ beattyB := by
  have hD : 0 < M.factorial := Nat.factorial_pos M
  refine ((beattyB_frequently_in_class M.factorial 1 hD).2).mono ?_
  rintro n ⟨hmod, hfract⟩
  refine ⟨(mem_threadClass_ofNat_iff 1 M n).mpr hmod, ?_⟩
  rw [beattyB_iff_fract]; linarith

/-- Odd members of `B` occur with unbounded index in the class (needed to read the
depth-one continued-fraction value of `2/n`). -/
theorem beatty_freq_thread_inB_odd (M : ℕ) :
    ∃ᶠ n in atTop, n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧ n ∈ beattyB ∧ n % 2 = 1 := by
  have hD : 0 < 2 * M.factorial := by have := Nat.factorial_pos M; omega
  refine ((beattyB_frequently_in_class (2 * M.factorial) 1 hD).1).mono ?_
  rintro n ⟨hmod, hfract⟩
  have hme : n ≡ 1 [MOD 2 * M.factorial] := hmod
  refine ⟨(mem_threadClass_ofNat_iff 1 M n).mpr ?_, (beattyB_iff_fract n).mpr hfract, ?_⟩
  · exact hme.of_dvd ⟨2, by ring⟩
  · have h2 : n ≡ 1 [MOD 2] := hme.of_dvd ⟨M.factorial, rfl⟩
    simpa [Nat.ModEq] using h2

/-- Odd non-members of `B` occur with unbounded index in the class. -/
theorem beatty_freq_thread_notB_odd (M : ℕ) :
    ∃ᶠ n in atTop, n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M ∧ n ∉ beattyB ∧ n % 2 = 1 := by
  have hD : 0 < 2 * M.factorial := by have := Nat.factorial_pos M; omega
  refine ((beattyB_frequently_in_class (2 * M.factorial) 1 hD).2).mono ?_
  rintro n ⟨hmod, hfract⟩
  have hme : n ≡ 1 [MOD 2 * M.factorial] := hmod
  refine ⟨(mem_threadClass_ofNat_iff 1 M n).mpr ?_, ?_, ?_⟩
  · exact hme.of_dvd ⟨2, by ring⟩
  · rw [beattyB_iff_fract]; linarith
  · have h2 : n ≡ 1 [MOD 2] := hme.of_dvd ⟨M.factorial, rfl⟩
    simpa [Nat.ModEq] using h2

/-- On `B` the separator has value `2/n`. -/
theorem beattySeparator_eq_two (n : ℕ) (h : n ∈ beattyB) : beattySeparator n = 2 / (n : ℝ) := by
  simp [beattySeparator, h]

/-- Off `B` the separator has value `1/n`. -/
theorem beattySeparator_eq_one (n : ℕ) (h : n ∉ beattyB) : beattySeparator n = 1 / (n : ℝ) := by
  simp [beattySeparator, h]

/-- The expansion-order incompatibility for the lower separator, exactly the R4
decay engine transplanted: from second-order flatness of a single rational
function on the thread class (where `B` forces the value `2/n` and its complement
forces `1/n`) the two `expansion_order_of_eval_decay` verdicts are incompatible. -/
theorem armB_beatty_sample_decay (P Q : Polynomial ℚ) (hQ : Q ≠ 0) (M : ℕ)
    (hflat : ∀ᶠ n : ℕ in atTop,
      n ∈ QPCF.ThreadClass (QPCF.ZHat.ofNat 1) M →
      Q.eval (n : ℚ) ≠ 0 ∧
      |beattySeparator n - (((P.eval (n : ℚ) : ℚ) : ℝ) /
        ((Q.eval (n : ℚ) : ℚ) : ℝ))| ≤ (n : ℝ) ^ (-2 : ℤ)) :
    (P * Polynomial.X - 2 * Q = 0 ∨
      (P * Polynomial.X - 2 * Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree) ∧
    (P * Polynomial.X - Q = 0 ∨
      (P * Polynomial.X - Q).natDegree + 2 ≤ (Q * Polynomial.X).natDegree) := by
  have := @QPCF.expansion_order_of_eval_decay
  constructor
  · contrapose! this
    refine ⟨P * Polynomial.X - 2 * Q, Q * Polynomial.X, ?_, 2, 1,
      {n : ℕ | n ∈ ThreadClass (ZHat.ofNat 1) M ∧ beattySeparator n = 2 / (n : ℝ)}, ?_, ?_, this⟩
    · simp [hQ]
    · refine (beatty_freq_thread_inB M).mono ?_
      rintro n ⟨hc, hb⟩
      exact ⟨hc, beattySeparator_eq_two n hb⟩
    · filter_upwards [hflat, Filter.eventually_gt_atTop 0] with n hn hn0 hmem
      obtain ⟨hclass, hval⟩ := hmem
      obtain ⟨hQn, hbound⟩ := hn hclass
      rw [hval] at hbound
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hQR : ((Q.eval (n : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hQn
      have hEq : (((P * Polynomial.X - 2 * Q).eval (n : ℚ) : ℚ) : ℝ) /
            (((Q * Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
          = (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 2 / (n : ℝ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        push_cast; field_simp
      rw [hEq, show (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 2 / (n : ℝ)
            = -(2 / (n : ℝ) - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) by ring,
        abs_neg, one_mul]
      exact hbound
  · contrapose! this
    refine ⟨P * Polynomial.X - Q, Q * Polynomial.X, ?_, 2, 1,
      {n : ℕ | n ∈ ThreadClass (ZHat.ofNat 1) M ∧ beattySeparator n = 1 / (n : ℝ)}, ?_, ?_, this⟩
    · simp [hQ]
    · refine (beatty_freq_thread_notB M).mono ?_
      rintro n ⟨hc, hb⟩
      exact ⟨hc, beattySeparator_eq_one n hb⟩
    · filter_upwards [hflat, Filter.eventually_gt_atTop 0] with n hn hn0 hmem
      obtain ⟨hclass, hval⟩ := hmem
      obtain ⟨hQn, hbound⟩ := hn hclass
      rw [hval] at hbound
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hQR : ((Q.eval (n : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hQn
      have hEq : (((P * Polynomial.X - Q).eval (n : ℚ) : ℚ) : ℝ) /
            (((Q * Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
          = (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 1 / (n : ℝ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
        push_cast; field_simp
      rw [hEq, show (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 1 / (n : ℝ)
            = -(1 / (n : ℝ) - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) by ring,
        abs_neg, one_mul]
      exact hbound

/-- No single rational function is second-order flat against the separator on the
thread through `1`: `B` and its complement both occur with unbounded index there. -/
theorem beattySeparator_not_armB_at_one :
    ¬ QPCF.ArmB beattySeparator (QPCF.ZHat.ofNat 1) := by
  intro h
  obtain ⟨P, Q, hQ, hflat⟩ := h
  obtain ⟨M, hM⟩ := hflat 2
  exact QPCF.Beta.incompatible_square_sample_decay P Q hQ
    (armB_beatty_sample_decay P Q hQ M hM)

/-- No depth-one tracking polynomial works on the thread through `1`: the odd
members of `B` pin it to `(X-1)/2`, while the odd non-members pin it to `X`. -/
theorem beattySeparator_not_armA_at_one :
    ¬ QPCF.ArmA' beattySeparator (QPCF.ZHat.ofNat 1) 1 := by
  intro h
  obtain ⟨M, p, htrack, _, _⟩ := h
  have htrack1 := htrack 1
  have hpoly_eq : ∀ (a b : Polynomial ℚ), Set.Infinite {x : ℚ | a.eval x = b.eval x} → a = b := by
    intro a b hinf
    by_contra hne
    exact hinf (Set.Finite.subset ((a - b).roots.toFinset.finite_toSet)
      (fun x hx => by
        simp only [Set.mem_setOf_eq] at hx
        simp only [Multiset.mem_toFinset, Finset.mem_coe]
        rw [Polynomial.mem_roots (sub_ne_zero.mpr hne)]
        simp [hx]))
  have hfreqA : ∃ᶠ (n : ℕ) in atTop, (p 1).eval (n : ℚ) = ((n : ℚ) - 1) / 2 := by
    have hfreq := beatty_freq_thread_inB_odd M
    refine (hfreq.and_eventually (htrack1.and (Filter.eventually_ge_atTop 3))).mono ?_
    rintro n ⟨⟨hclass, hb, hodd⟩, htr, hge3⟩
    have hsep : beattySeparator n = 2 / (n : ℝ) := beattySeparator_eq_two n hb
    have hreal : (((p 1).eval (n : ℚ) : ℚ) : ℝ) = ((n : ℝ) - 1) / 2 := by
      have h1 := htr hclass
      rw [show ((1 : Fin (1 + 1)) : ℕ) = 1 from rfl, hsep,
        QPCF.Beta.realPQ_one_two_div_odd_nat hge3 hodd] at h1
      exact h1.symm
    exact_mod_cast hreal
  have hfreqB : ∃ᶠ (n : ℕ) in atTop, (p 1).eval (n : ℚ) = (n : ℚ) := by
    have hfreq := beatty_freq_thread_notB_odd M
    refine (hfreq.and_eventually (htrack1.and (Filter.eventually_ge_atTop 2))).mono ?_
    rintro n ⟨⟨hclass, hb, hodd⟩, htr, hge2⟩
    have hsep : beattySeparator n = 1 / (n : ℝ) := beattySeparator_eq_one n hb
    have hreal : (((p 1).eval (n : ℚ) : ℚ) : ℝ) = (n : ℝ) := by
      have h1 := htr hclass
      rw [show ((1 : Fin (1 + 1)) : ℕ) = 1 from rfl, hsep,
        QPCF.Beta.realPQ_one_one_div_nat hge2] at h1
      exact h1.symm
    exact_mod_cast hreal
  set qA : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) with hqA
  have hinfA : Set.Infinite {x : ℚ | (p 1).eval x = qA.eval x} := by
    have hnat : Set.Infinite {n : ℕ | (p 1).eval (n : ℚ) = ((n : ℚ) - 1) / 2} :=
      Nat.frequently_atTop_iff_infinite.mp hfreqA
    have himg := hnat.image (f := (Nat.cast : ℕ → ℚ)) (Set.injOn_of_injective Nat.cast_injective)
    refine himg.mono ?_
    rintro x ⟨n, hn, rfl⟩
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [hn, hqA]; simp; ring
  have hinfB : Set.Infinite {x : ℚ | (p 1).eval x = (Polynomial.X : Polynomial ℚ).eval x} := by
    have hnat : Set.Infinite {n : ℕ | (p 1).eval (n : ℚ) = (n : ℚ)} :=
      Nat.frequently_atTop_iff_infinite.mp hfreqB
    have himg := hnat.image (f := (Nat.cast : ℕ → ℚ)) (Set.injOn_of_injective Nat.cast_injective)
    refine himg.mono ?_
    rintro x ⟨n, hn, rfl⟩
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [hn]; simp
  have hA : p 1 = qA := hpoly_eq _ _ hinfA
  have hB : p 1 = Polynomial.X := hpoly_eq _ _ hinfB
  have hcontra : qA = (Polynomial.X : Polynomial ℚ) := hA ▸ hB
  have h0 := congr_arg (Polynomial.eval (0 : ℚ)) hcontra
  rw [hqA] at h0; simp at h0

/-- The lower separator is not in the certified thread-relative space. -/
theorem beattySeparator_not_mem_SCF : beattySeparator ∉ QPCF.SCF_TR' := by
  intro h
  rcases h (QPCF.ZHat.ofNat 1) with hB | ⟨hA, _⟩
  · exact beattySeparator_not_armB_at_one hB
  · exact beattySeparator_not_armA_at_one (hA 1)

/-- Non-membership of the lower separator in `SGamma EP`: via `SGamma_EP_eq_SCF`
it suffices to refute thread-resolution at one thread; the irrational-rotation
density then powers the R4 exclusion arms. -/
theorem beattySeparator_not_mem_SGamma_EP :
    beattySeparator ∉ SGamma EP := by
  rw [SGamma_EP_eq_SCF]
  exact beattySeparator_not_mem_SCF

/-- The lower separator theorem: `SGamma EP ⊊ SGamma BeattyStructure`. -/
theorem lower_separator : SGamma EP ⊂ SGamma BeattyStructure := by
  refine ⟨SGamma_EP_subset_Beatty, ?_⟩
  intro h
  exact beattySeparator_not_mem_SGamma_EP (h beattySeparator_mem_SGamma_Beatty)

/-! ## Item 3 — the upper separator: `SGamma BeattyStructure ⊊ SGamma ⊤` -/

/-- Membership of the certified square separator in `SGamma ⊤`, transported along
`SGamma_top_eq_SBeta`. -/
theorem squareSeparator_mem_SGamma_top :
    QPCF.Beta.squareSeparator ∈ SGamma (⊤ : GoverningStructure) := by
  rw [SGamma_top_eq_SBeta]
  exact QPCF.Beta.regression_R4_square_separator.1

/-- The set of perfect squares is infinite. -/
theorem squares_infinite : {n : ℕ | ∃ q, n = q ^ 2}.Infinite := by
  have hinj : Function.Injective (fun q : ℕ => q ^ 2) := fun a b hab => by
    simpa using Nat.pow_left_injective (by norm_num) hab
  exact Set.infinite_of_injective_forall_mem hinj (fun q => ⟨q, rfl⟩)

instance sqNeBot :
    (Filter.cofinite ⊓ Filter.principal {n : ℕ | ∃ q, n = q ^ 2}).NeBot :=
  cofinite_inf_principal_neBot_iff.mpr squares_infinite

/-- A free `ℕ`-ultrafilter concentrated on the squares. -/
noncomputable def sqF : Ultrafilter ℕ :=
  Ultrafilter.of (Filter.cofinite ⊓ Filter.principal {n : ℕ | ∃ q, n = q ^ 2})

theorem sqF_squares : {n : ℕ | ∃ q, n = q ^ 2} ∈ sqF :=
  Ultrafilter.of_le _ (Filter.mem_inf_of_right (Filter.mem_principal_self _))

theorem sqF_free : ∀ s : Set ℕ, sᶜ.Finite → s ∈ sqF := fun s hs =>
  Ultrafilter.of_le _ (Filter.mem_inf_of_left (by simpa [Filter.mem_cofinite] using hs))

theorem sqF_infinite (A : Set ℕ) (hA : A ∈ sqF) : A.Infinite := by
  intro hfin
  have hc : Aᶜ ∈ sqF := sqF_free Aᶜ (by simpa using hfin)
  have h := Filter.inter_mem hA hc
  rw [Set.inter_compl_self] at h
  exact sqF.empty_notMem h

/-- The free `BeattyStructure`-ultrafilter obtained by restricting `sqF`. Every
member carries infinitely many squares (from `sqF`) and, by the density
dichotomy, infinitely many non-squares. -/
noncomputable def sqU : gammaRemainder BeattyStructure := by
  refine ⟨{ Mem := fun S => S.1 ∈ sqF
            empty_not_mem := ?_
            inter_mem := ?_
            superset_mem := ?_
            decisive := ?_ }, ?_⟩
  · simp [Ultrafilter.empty_notMem]
  · intro S T hS hT; exact Filter.inter_mem hS hT
  · intro S T hST hS; exact Filter.mem_of_superset hS hST
  · intro S; exact sqF.mem_or_compl_mem S.1
  · intro S hS; exact sqF_free S.1 hS

/-- Bridge: a circle point in `π '' Ioo c d` with `0 ≤ c`, `d ≤ 1` pins the
fractional part of any real representative. All the `Int.fract`/circle coercion
bookkeeping is concentrated here (and in `AddCircle.coe_fract`). -/
theorem fract_mem_of_coe_mem {c d x : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (hx : ((x : ℝ) : AddCircle (1 : ℝ)) ∈ (fun t : ℝ => (t : AddCircle (1 : ℝ))) '' Set.Ioo c d) :
    Int.fract x ∈ Set.Ioo c d := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨w, hw, hwx⟩ := hx
  have hcirc : ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (w : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_fract]; exact hwx.symm
  have hfx01 : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg _, by have := Int.fract_lt_one x; linarith⟩
  have hw01 : w ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨le_trans hc (le_of_lt hw.1), by have := lt_of_lt_of_le hw.2 hd; linarith⟩
  have hfeq : Int.fract x = w := (AddCircle.coe_eq_coe_iff_of_mem_Ico hfx01 hw01).mp hcirc
  rw [hfeq]; exact hw

/-- **Syndetic visits.** For an irrational rotation `β` and a nondegenerate
subinterval `(c,d) ⊆ [0,1]`, there is a uniform bound `G` such that from *any*
starting point the forward orbit lands in `(c,d)` within `G` steps. Proof: the
open sets `{y | fract(y + j·β) ∈ (c,d)}`, `j ≤ ...`, cover the compact circle
(every orbit is dense, `nat_orbit_dense`), so a finite subcover gives `G`. -/
theorem visits_syndetic (β : ℝ) (hβ : Irrational β) (c d : ℝ)
    (hcd : c < d) (hc : 0 ≤ c) (hd : d ≤ 1) :
    ∃ G : ℕ, ∀ y : ℝ, ∃ j : ℕ, j ≤ G ∧ Int.fract (y + j * β) ∈ Set.Ioo c d := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  classical
  -- `W` is the open image of `(c,d)` in the circle; `A j` is its rotation preimage.
  set W : Set (AddCircle (1 : ℝ)) := (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo c d with hW
  have hWopen : IsOpen W :=
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo
  have hWne : W.Nonempty := ⟨_, ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  set A : ℕ → Set (AddCircle (1 : ℝ)) :=
    fun j => (fun z => z + j • (β : AddCircle (1 : ℝ))) ⁻¹' W with hA
  have hAopen : ∀ j, IsOpen (A j) := fun j => hWopen.preimage (by continuity)
  -- Every point's forward orbit is dense, hence meets the open nonempty `W`.
  have hcover : (Set.univ : Set (AddCircle (1 : ℝ))) ⊆ ⋃ j : ℕ, A j := by
    intro z _
    have hdz : DenseRange (fun j : ℕ => z + j • (β : AddCircle (1 : ℝ))) :=
      ((Homeomorph.addLeft z).surjective.denseRange).comp (nat_orbit_dense β hβ)
        (Homeomorph.addLeft _).continuous
    obtain ⟨j, hj⟩ := hdz.exists_mem_open hWopen hWne
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A hAopen hcover
  rcases t.eq_empty_or_nonempty with rfl | htne
  · exact absurd (ht (Set.mem_univ ((0 : ℝ) : AddCircle (1 : ℝ)))) (by simp)
  refine ⟨t.max' htne, fun y => ?_⟩
  obtain ⟨j, hjt, hj⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ((y : ℝ) : AddCircle (1 : ℝ))))
  refine ⟨j, t.le_max' j hjt, ?_⟩
  -- Push the circle membership down to the fractional part through the two bridges.
  have hco : ((y + j * β : ℝ) : AddCircle (1 : ℝ))
      = (y : AddCircle (1 : ℝ)) + j • (β : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add]; congr 1
    rw [← nsmul_eq_mul]; exact map_nsmul (QuotientAddGroup.mk' _) j β
  have hmemW : ((y + j * β : ℝ) : AddCircle (1 : ℝ)) ∈ W := by rw [hco]; exact hj
  exact fract_mem_of_coe_mem hc hd hmemW

/-- **An infinite cell has bounded gaps.** If a cell's congruences have solution
`a` (with positive modulus `L`) and its interval data contains a nondegenerate
`(cc,dd)`, then the cell `{n ≡ a [MOD L] ∧ {n√2} ∈ U}` meets every length-`G`
window: apply `visits_syndetic` at `β = L·√2` to the base residue. -/
theorem cell_bounded_gaps (c : Cell) (a : ℕ) (cc dd : ℝ)
    (ha : cellCong c.1 a) (hL : 0 < Density.congModulus c.1)
    (hcd : cc < dd) (hc0 : 0 ≤ cc) (hd1 : dd ≤ 1) (hsub : Set.Ioo cc dd ⊆ c.2) :
    ∃ G : ℕ, ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k ≤ m + G ∧ k ∈ cellSet c := by
  set L := Density.congModulus c.1 with hLdef
  have hβ : Irrational ((L : ℝ) * Real.sqrt 2) := irrational_sqrt_two.natCast_mul (by omega)
  obtain ⟨G0, hG0⟩ := visits_syndetic ((L : ℝ) * Real.sqrt 2) hβ cc dd hcd hc0 hd1
  have hcong_iff : {n : ℕ | cellCong c.1 n} = {n : ℕ | n ≡ a [MOD L]} :=
    Density.nat_multiCong_eq_class c.1 a ha
  refine ⟨(G0 + 2) * L, fun m => ?_⟩
  have hrL : a % L < L := Nat.mod_lt _ hL
  have hqle : m / L * L ≤ m := Nat.div_mul_le_self m L
  have hq2 : m < m / L * L + L := by
    have h1 := Nat.div_add_mod m L
    have h2 := Nat.mod_lt m hL
    have h3 : m / L * L = L * (m / L) := Nat.mul_comm _ _
    omega
  set b1 : ℕ := a % L + m / L * L + L with hb1
  obtain ⟨j, hjG0, hjfract⟩ := hG0 ((b1 : ℝ) * Real.sqrt 2)
  have hjL : j * L ≤ G0 * L := by gcongr
  have hexp : (G0 + 2) * L = G0 * L + 2 * L := by ring
  refine ⟨b1 + j * L, by omega, by omega, ?_⟩
  refine ⟨?_, ?_⟩
  · -- congruence part
    have heq : b1 + j * L = a % L + (m / L + 1 + j) * L := by rw [hb1]; ring
    have hmod : a % L + (m / L + 1 + j) * L ≡ a [MOD L] := by
      unfold Nat.ModEq; simp [Nat.add_mul_mod_self_right]
    have hmem : (b1 + j * L) ∈ {n : ℕ | n ≡ a [MOD L]} := by rw [heq]; exact hmod
    rw [← hcong_iff] at hmem
    exact hmem
  · -- fractional part
    show Int.fract (((b1 + j * L : ℕ) : ℝ) * Real.sqrt 2) ∈ c.2
    apply hsub
    have hcast : ((b1 + j * L : ℕ) : ℝ) * Real.sqrt 2
        = (b1 : ℝ) * Real.sqrt 2 + (j : ℝ) * ((L : ℝ) * Real.sqrt 2) := by push_cast; ring
    rw [hcast]; exact hjfract

/-- Every `BeattyCarrier` set has a Beatty normal form. -/
theorem beatty_normal_form {S : Set ℕ} (h : BeattyCarrier S) : HasNF S := by
  induction h with
  | sturmian a b => exact hasNF_sturmian a b
  | ep h => exact hasNF_ep h
  | compl _ ih => exact hasNF_compl ih
  | union _ _ ihS ihT => exact hasNF_union ihS ihT
  | inter _ _ ihS ihT => exact hasNF_inter ihS ihT

/-- An infinite finite-union of cells has an infinite cell. -/
theorem exists_infinite_cell (cells : List Cell) (h : (cellsUnion cells).Infinite) :
    ∃ c ∈ cells, (cellSet c).Infinite := by
  induction cells with
  | nil => simp only [cellsUnion, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.infinite_coe_iff, Set.not_infinite] at h; exact absurd Set.finite_empty h
  | cons c rest ih =>
    rw [cellsUnion_cons, Set.infinite_union] at h
    rcases h with hc | hr
    · exact ⟨c, List.mem_cons_self, hc⟩
    · obtain ⟨c', hc', hc'inf⟩ := ih hr
      exact ⟨c', List.mem_cons_of_mem _ hc', hc'inf⟩

/-- **Density dichotomy** (the slice's named risk). Every infinite member of
`BeattyStructure` contains infinitely many non-squares: it has a Beatty normal
form (`beatty_normal_form`); being infinite off a finite set, one of its cells
is infinite (`exists_infinite_cell`); that cell has a nondegenerate interval
(`cellSet_infinite_structure`), hence bounded gaps (`cell_bounded_gaps`), hence
infinitely many non-squares (`Density.boundedGaps_nonsquares_infinite`); these
transfer to `S` off the finite exceptional set. -/
theorem beatty_nonsquares_infinite (S : Set ℕ) (hS : S ∈ BeattyStructure) (hinf : S.Infinite) :
    {n : ℕ | n ∈ S ∧ ¬ ∃ q, n = q ^ 2}.Infinite := by
  obtain ⟨cells, F, hIFIU, hagree⟩ := beatty_normal_form hS
  -- The finite union of cells is infinite (it agrees with `S` off `F`).
  have hcu_inf : (cellsUnion cells).Infinite := by
    have hsub : S \ (F : Set ℕ) ⊆ cellsUnion cells := by
      intro n hn
      exact (hagree n hn.2).mp hn.1
    exact (hinf.diff F.finite_toSet).mono hsub
  obtain ⟨c, hc_mem, hc_inf⟩ := exists_infinite_cell cells hcu_inf
  have hc_IFIU := hIFIU c hc_mem
  obtain ⟨a, cc, dd, ha, hcc0, hccdd, hdd1, hsub⟩ :=
    cellSet_infinite_structure c hc_IFIU hc_inf
  -- The modulus is positive (else the congruence class, hence the cell, is finite).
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
  obtain ⟨G, hG⟩ := cell_bounded_gaps c a cc dd ha hL hccdd hcc0 hdd1 hsub
  have hcell_ns := Density.boundedGaps_nonsquares_infinite (cellSet c) G hG
  -- Transfer the non-squares from the cell to `S`, off the finite set `F`.
  refine (hcell_ns.diff F.finite_toSet).mono ?_
  intro n hn
  obtain ⟨⟨hnc, hnsq⟩, hnF⟩ := hn
  have hnF' : n ∉ F := by simpa using hnF
  have hnS : n ∈ S := (hagree n hnF').mpr (mem_cellsUnion.mpr ⟨c, hc_mem, hnc⟩)
  exact ⟨hnS, hnsq⟩

theorem sqU_mem_squares_infinite (S : BSet BeattyStructure) (h : sqU.1.Mem S) :
    {n : ℕ | n ∈ S.1 ∧ ∃ q, n = q ^ 2}.Infinite := by
  have hInS : S.1 ∈ sqF := h
  refine (sqF_infinite _ (Filter.inter_mem hInS sqF_squares)).mono ?_
  rintro n ⟨h1, h2⟩; exact ⟨h1, h2⟩

theorem sqU_mem_nonsquares_infinite (S : BSet BeattyStructure) (h : sqU.1.Mem S) :
    {n : ℕ | n ∈ S.1 ∧ ¬ ∃ q, n = q ^ 2}.Infinite :=
  beatty_nonsquares_infinite S.1 S.2 (sqF_infinite _ h)

/-- On squares the certified separator has value `2/n`. -/
theorem sqSep_eq_two (n : ℕ) (h : ∃ q, n = q ^ 2) :
    QPCF.Beta.squareSeparator n = 2 / (n : ℝ) := by simp [QPCF.Beta.squareSeparator, h]

/-- Off the squares the certified separator has value `1/n`. -/
theorem sqSep_eq_one (n : ℕ) (h : ¬ ∃ q, n = q ^ 2) :
    QPCF.Beta.squareSeparator n = 1 / (n : ℝ) := by simp [QPCF.Beta.squareSeparator, h]

/-- The depth-one continued-fraction value of `2/n` is strictly below `n`
(either `(n-1)/2` for odd `n` or `n/2` for even `n`). -/
theorem realPQ_one_two_div_lt (n : ℕ) (hn : 3 ≤ n) : QPCF.realPQ 1 (2 / (n : ℝ)) < n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    have hm : 2 ≤ m := by omega
    have h2 : (2 : ℝ) / ((m + m : ℕ) : ℝ) = 1 / (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      push_cast; field_simp; ring
    rw [h2, QPCF.Beta.realPQ_one_one_div_nat hm]
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    push_cast; linarith
  · rw [QPCF.Beta.realPQ_one_two_div_odd_nat hn (Nat.odd_iff.mp ho)]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith

/-- Arm B fails for the square separator at `sqU`: every member meets both the
squares (value `2/n`) and the non-squares (value `1/n`) with unbounded index, so
no single rational function is second-order flat. -/
theorem squareSeparator_not_armBGamma_sqU :
    ¬ ArmBGamma BeattyStructure QPCF.Beta.squareSeparator sqU := by
  rintro ⟨P, Q, hQ, h⟩
  obtain ⟨S, hSmem, hflat⟩ := h 2
  refine QPCF.Beta.incompatible_square_sample_decay P Q hQ ?_
  have hsqinf := sqU_mem_squares_infinite S hSmem
  have hnsinf := sqU_mem_nonsquares_infinite S hSmem
  have hexp := @QPCF.expansion_order_of_eval_decay
  constructor
  · contrapose! hexp
    refine ⟨P * Polynomial.X - 2 * Q, Q * Polynomial.X, ?_, 2, 1,
      {n : ℕ | n ∈ S.1 ∧ QPCF.Beta.squareSeparator n = 2 / (n : ℝ)}, ?_, ?_, hexp⟩
    · simp [hQ]
    · rw [← Nat.frequently_atTop_iff_infinite] at hsqinf
      refine hsqinf.mono ?_
      rintro n ⟨hnS, hsq⟩; exact ⟨hnS, sqSep_eq_two n hsq⟩
    · filter_upwards [hflat, Filter.eventually_gt_atTop 0] with n hn hn0 hmem
      obtain ⟨hnS, hval⟩ := hmem
      obtain ⟨hQn, hbound⟩ := hn hnS
      rw [hval] at hbound
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hQR : ((Q.eval (n : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hQn
      have hEq : (((P * Polynomial.X - 2 * Q).eval (n : ℚ) : ℚ) : ℝ) /
            (((Q * Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
          = (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 2 / (n : ℝ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        push_cast; field_simp
      rw [hEq, show (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 2 / (n : ℝ)
            = -(2 / (n : ℝ) - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) by ring,
        abs_neg, one_mul]
      exact hbound
  · contrapose! hexp
    refine ⟨P * Polynomial.X - Q, Q * Polynomial.X, ?_, 2, 1,
      {n : ℕ | n ∈ S.1 ∧ QPCF.Beta.squareSeparator n = 1 / (n : ℝ)}, ?_, ?_, hexp⟩
    · simp [hQ]
    · rw [← Nat.frequently_atTop_iff_infinite] at hnsinf
      refine hnsinf.mono ?_
      rintro n ⟨hnS, hns⟩; exact ⟨hnS, sqSep_eq_one n hns⟩
    · filter_upwards [hflat, Filter.eventually_gt_atTop 0] with n hn hn0 hmem
      obtain ⟨hnS, hval⟩ := hmem
      obtain ⟨hQn, hbound⟩ := hn hnS
      rw [hval] at hbound
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hQR : ((Q.eval (n : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hQn
      have hEq : (((P * Polynomial.X - Q).eval (n : ℚ) : ℚ) : ℝ) /
            (((Q * Polynomial.X).eval (n : ℚ) : ℚ) : ℝ)
          = (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 1 / (n : ℝ) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
        push_cast; field_simp
      rw [hEq, show (((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) - 1 / (n : ℝ)
            = -(1 / (n : ℝ) - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) by ring,
        abs_neg, one_mul]
      exact hbound

/-- Arm A (depth one) fails for the square separator at `sqU`: the non-squares pin
the tracking polynomial to `X`, but then a large square in the same member forces
`realPQ 1 (2/n) = n`, contradicting `realPQ_one_two_div_lt`. -/
theorem squareSeparator_not_armAGamma_sqU :
    ¬ ArmAGamma BeattyStructure QPCF.Beta.squareSeparator sqU 1 := by
  rintro ⟨S, hSmem, p, htrack, _, _⟩
  have htrack1 := htrack 1
  have hns := sqU_mem_nonsquares_infinite S hSmem
  have hsq := sqU_mem_squares_infinite S hSmem
  have hp1X : p 1 = Polynomial.X := by
    have hfreq : ∃ᶠ (n : ℕ) in atTop, (p 1).eval (n : ℚ) = (n : ℚ) := by
      rw [← Nat.frequently_atTop_iff_infinite] at hns
      refine (hns.and_eventually (htrack1.and (Filter.eventually_ge_atTop 2))).mono ?_
      rintro n ⟨⟨hnS, hnns⟩, htr, hge2⟩
      have hsep := sqSep_eq_one n hnns
      have h1 := htr hnS
      rw [show ((1 : Fin (1 + 1)) : ℕ) = 1 from rfl, hsep,
        QPCF.Beta.realPQ_one_one_div_nat hge2] at h1
      have : (((p 1).eval (n : ℚ) : ℚ) : ℝ) = (n : ℝ) := h1.symm
      exact_mod_cast this
    have hinf : Set.Infinite {x : ℚ | (p 1).eval x = (Polynomial.X : Polynomial ℚ).eval x} := by
      have hnat : Set.Infinite {n : ℕ | (p 1).eval (n : ℚ) = (n : ℚ)} :=
        Nat.frequently_atTop_iff_infinite.mp hfreq
      have himg := hnat.image (f := (Nat.cast : ℕ → ℚ)) (Set.injOn_of_injective Nat.cast_injective)
      refine himg.mono ?_
      rintro x ⟨n, hn, rfl⟩; simp only [Set.mem_setOf_eq] at hn ⊢; rw [hn]; simp
    by_contra hne
    exact hinf (Set.Finite.subset ((p 1 - Polynomial.X).roots.toFinset.finite_toSet)
      (fun x hx => by
        simp only [Set.mem_setOf_eq] at hx
        simp only [Multiset.mem_toFinset, Finset.mem_coe]
        rw [Polynomial.mem_roots (sub_ne_zero.mpr hne)]; simp [hx]))
  rw [← Nat.frequently_atTop_iff_infinite] at hsq
  obtain ⟨n, ⟨hnS, hnsq⟩, htr, hge3⟩ :=
    (hsq.and_eventually (htrack1.and (Filter.eventually_ge_atTop 3))).exists
  have hsep := sqSep_eq_two n hnsq
  have h1 := htr hnS
  rw [show ((1 : Fin (1 + 1)) : ℕ) = 1 from rfl, hsep, hp1X] at h1
  simp only [Polynomial.eval_X] at h1
  have hval : QPCF.realPQ 1 (2 / (n : ℝ)) = (n : ℝ) := by exact_mod_cast h1
  have hlt := realPQ_one_two_div_lt n hge3
  rw [hval] at hlt
  exact lt_irrefl _ hlt

/-- Non-membership of the certified square separator in `SGamma BeattyStructure`,
via the density dichotomy for Beatty members: at `sqU` neither arm resolves. -/
theorem squareSeparator_not_mem_SGamma_Beatty :
    QPCF.Beta.squareSeparator ∉ SGamma BeattyStructure := by
  intro h
  rcases h sqU with hB | ⟨hA, _⟩
  · exact squareSeparator_not_armBGamma_sqU hB
  · exact squareSeparator_not_armAGamma_sqU (hA 1)

/-- The upper separator theorem: `SGamma BeattyStructure ⊊ SGamma ⊤`. -/
theorem upper_separator :
    SGamma BeattyStructure ⊂ SGamma (⊤ : GoverningStructure) := by
  refine ⟨SGamma_Beatty_subset_top, ?_⟩
  intro h
  exact squareSeparator_not_mem_SGamma_Beatty (h squareSeparator_mem_SGamma_top)

/-! ## Item 4 — the strict chain -/

/-- The program's closing theorem: the strict chain
`SGamma EP ⊊ SGamma BeattyStructure ⊊ SGamma ⊤`. -/
theorem strict_chain :
    SGamma EP ⊂ SGamma BeattyStructure ∧
    SGamma BeattyStructure ⊂ SGamma (⊤ : GoverningStructure) :=
  ⟨lower_separator, upper_separator⟩

end QPCF.Gamma
