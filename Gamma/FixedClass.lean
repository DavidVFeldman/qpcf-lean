import Forward.Part3Final

/-! # A governing family that is constant on no neighbourhood of a thread

The family `fcFamily : C(Ẑ, ℚ⸨X⸩)`, `fcFamily z = ∑_{k ≥ 1} δ_k(z) tᵏ` with
`δ_k(z) = 1` if `z ≡ 0 (mod k!)` and `0` otherwise, is continuous.  A sequence `a`
governed by it lies in the corrected continued-fraction space `S` (`SCF_TR'`), and
for every level `M` no single Laurent series governs `a` on the residue class
`ThreadClass 0 M = {n : M! ∣ n}` (`fixedClass_refutation`).

So governance on a residue class of a thread cannot be asked of one series at a
level fixed in advance: the level must grow with the order.  This is the compiled
form of the statement retired in `RequestProject/ConverseBridge.lean`
(`C4_governs_on_class`, kept there as a comment).
-/

namespace QPCF

open Filter Topology
open scoped LaurentSeries BigOperators Nat

set_option autoImplicit false

/-- `δ_k(z)`. -/
noncomputable def fcCoeff (z : ZHat) (k : ℕ) : ℚ :=
  if 1 ≤ k ∧ ZHat.proj k z = 0 then 1 else 0

/-- `∑_{k ≥ 1} δ_k(z) tᵏ`. -/
noncomputable def fcSeries (z : ZHat) : ℚ⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk (fcCoeff z))

theorem fcSeries_coeff (z : ZHat) (k : ℤ) :
    (fcSeries z).coeff k = if k < 0 then 0 else fcCoeff z k.natAbs := by
  rw [fcSeries, PowerSeries.coeff_coe, PowerSeries.coeff_mk]

/-- Agreement at level `P` forces agreement of the coefficients through `tᴾ`. -/
theorem fcSeries_coeff_eq_of_proj_eq {x y : ZHat} {P : ℕ}
    (h : ZHat.proj P y = ZHat.proj P x) (k : ℤ) (hk : k ≤ P) :
    (fcSeries y).coeff k = (fcSeries x).coeff k := by
  rw [fcSeries_coeff, fcSeries_coeff]
  by_cases hneg : k < 0
  · rw [if_pos hneg, if_pos hneg]
  · rw [if_neg hneg, if_neg hneg]
    have hle : k.natAbs ≤ P := by omega
    have hp : ZHat.proj k.natAbs y = ZHat.proj k.natAbs x := by
      rw [← ZHat.proj_mono y hle, ← ZHat.proj_mono x hle, h]
    unfold fcCoeff
    rw [hp]

theorem continuous_fcSeries : Continuous fcSeries := by
  refine continuous_laurentSeries_of_eventually_coeff_eq_below _ ?_
  intro x K
  have hopen : IsOpen {y : ZHat | ZHat.proj K.toNat y = ZHat.proj K.toNat x} :=
    (ZHat.continuous_proj K.toNat).isOpen_preimage {ZHat.proj K.toNat x} (isOpen_discrete _)
  filter_upwards [hopen.mem_nhds (show x ∈ {y : ZHat | ZHat.proj K.toNat y =
      ZHat.proj K.toNat x} from rfl)] with y hy
  intro k hk
  exact fcSeries_coeff_eq_of_proj_eq hy k (by omega)

/-- The family as a continuous map. -/
noncomputable def fcFamily : C(ZHat, ℚ⸨X⸩) := ⟨fcSeries, continuous_fcSeries⟩

theorem natCast_zmod_eq_zero_of_dvd {d n : ℕ} (h : d ∣ n) : (n : ZMod d) = 0 := by
  obtain ⟨q, rfl⟩ := h
  push_cast
  simp

theorem pval_eq_of_coeff {f g : ℚ⸨X⸩} {N : ℤ} (h : ∀ k ≤ N, f.coeff k = g.coeff k)
    (n : ℕ) : pval f N n = pval g N n := by
  unfold pval
  refine finsum_congr fun k => finsum_congr fun hk => ?_
  rw [h k hk]

/-- On a frequent subclass of a level-`M` class of the thread `0` where the family
has fixed coefficients through order `K`, a series governing `a` on the whole class
has those coefficients. -/
theorem fc_coeff_of_subclass {a : ℕ → ℝ} (ha : GovC fcFamily a) (M : ℕ) (L : ℚ⸨X⸩)
    (hL : GovernsOn (ThreadClass 0 M) L a) (S : Set ℕ) (hS : ∃ᶠ n in atTop, n ∈ S)
    (hST : S ⊆ ThreadClass 0 M) (K : ℤ) (G : ℚ⸨X⸩)
    (hG : ∀ n ∈ S, ∀ k ≤ K, (fcSeries (ZHat.ofNat n)).coeff k = G.coeff k) :
    L.coeff K = G.coeff K := by
  have hA : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S →
      |a n - pval L K n| ≤ C * (n : ℝ) ^ (-(K + 1)) := by
    obtain ⟨C, hC⟩ := hL K
    exact ⟨C, hC.mono fun n hn hnS => hn (hST hnS)⟩
  have hB : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S →
      |a n - pval G K n| ≤ C * (n : ℝ) ^ (-(K + 1)) := by
    obtain ⟨C, hC⟩ := ha K
    refine ⟨C, hC.mono fun n hn hnS => ?_⟩
    have hp : pval (fcFamily (ZHat.ofNat n)) K n = pval G K n :=
      pval_eq_of_coeff (hG n hnS) n
    have hn' : |a n - pval (fcFamily (ZHat.ofNat n)) K n| ≤ C * (n : ℝ) ^ (-(K + 1)) := hn
    rw [hp] at hn'
    exact hn'
  exact part3_coeff_eq_of_common_governance a L G S hS K hA hB K le_rfl

/-- **No fixed level serves all orders.**  There is a sequence in the corrected
continued-fraction space `S` such that, for every level `M`, no Laurent series
governs it on the residue class `ThreadClass 0 M` of the thread `0`. -/
theorem fixedClass_refutation :
    ∃ a : ℕ → ℝ, a ∈ SCF_TR' ∧
      ∀ M : ℕ, ∀ L : ℚ⸨X⸩, ¬ GovernsOn (ThreadClass 0 M) L a := by
  obtain ⟨a, ha⟩ := GovC.exists fcFamily
  refine ⟨a, ?_, ?_⟩
  · rw [SCF_TR'_eq_govGenSubring]
    exact ⟨fcFamily, ha⟩
  intro M L hL
  set P : ℕ := M + 2 with hP
  have hMP : M ≤ P := by omega
  have hdvdM : M ! ∣ P ! := Nat.factorial_dvd_factorial hMP
  have hdvd1 : (M + 1)! ∣ P ! := Nat.factorial_dvd_factorial (by omega)
  -- the two subclasses
  set S1 : Set ℕ := {n | ∃ j : ℕ, n = j * P !} with hS1
  set S2 : Set ℕ := {n | ∃ j : ℕ, n = (M + 1)! + j * P !} with hS2
  have hfac : 0 < P ! := Nat.factorial_pos P
  have hfreq1 : ∃ᶠ n in atTop, n ∈ S1 := by
    refine Filter.frequently_atTop.mpr fun N0 => ⟨N0 * P !, ?_, N0, rfl⟩
    exact Nat.le_mul_of_pos_right N0 hfac
  have hfreq2 : ∃ᶠ n in atTop, n ∈ S2 := by
    refine Filter.frequently_atTop.mpr fun N0 => ⟨(M + 1)! + N0 * P !, ?_, N0, rfl⟩
    have := Nat.le_mul_of_pos_right N0 hfac
    omega
  have hsub1 : S1 ⊆ ThreadClass 0 M := by
    rintro n ⟨j, rfl⟩
    show ZHat.proj M (ZHat.ofNat (j * P !)) = ZHat.proj M 0
    rw [ZHat.proj_ofNat, map_zero]
    exact natCast_zmod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvdM j)
  have hsub2 : S2 ⊆ ThreadClass 0 M := by
    rintro n ⟨j, rfl⟩
    show ZHat.proj M (ZHat.ofNat ((M + 1)! + j * P !)) = ZHat.proj M 0
    rw [ZHat.proj_ofNat, map_zero]
    refine natCast_zmod_eq_zero_of_dvd (Nat.dvd_add ?_ (Dvd.dvd.mul_left hdvdM j))
    exact Nat.factorial_dvd_factorial (by omega)
  -- coefficient of `t^P` along each subclass
  have h1 := fc_coeff_of_subclass ha M L hL S1 hfreq1 hsub1 (P : ℤ)
    (fcSeries (ZHat.ofNat 0)) (by
      rintro n ⟨j, rfl⟩ k hk
      refine fcSeries_coeff_eq_of_proj_eq ?_ k hk
      rw [ZHat.proj_ofNat, ZHat.proj_ofNat, Nat.cast_zero]
      exact natCast_zmod_eq_zero_of_dvd (Dvd.intro_left j rfl))
  have h2 := fc_coeff_of_subclass ha M L hL S2 hfreq2 hsub2 (P : ℤ)
    (fcSeries (ZHat.ofNat (M + 1)!)) (by
      rintro n ⟨j, rfl⟩ k hk
      refine fcSeries_coeff_eq_of_proj_eq ?_ k hk
      rw [ZHat.proj_ofNat, ZHat.proj_ofNat, Nat.cast_add,
        natCast_zmod_eq_zero_of_dvd (Dvd.intro_left j rfl), add_zero])
  have hv1 : (fcSeries (ZHat.ofNat 0)).coeff (P : ℤ) = 1 := by
    rw [fcSeries_coeff, if_neg (by omega), show ((P : ℤ)).natAbs = P from rfl]
    unfold fcCoeff
    rw [if_pos ⟨by omega, by rw [ZHat.proj_ofNat, Nat.cast_zero]⟩]
  have hv2 : (fcSeries (ZHat.ofNat (M + 1)!)).coeff (P : ℤ) = 0 := by
    rw [fcSeries_coeff, if_neg (by omega), show ((P : ℤ)).natAbs = P from rfl]
    unfold fcCoeff
    rw [if_neg]
    rintro ⟨-, h0⟩
    rw [ZHat.proj_ofNat] at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero,
      Nat.mod_eq_of_lt ((Nat.factorial_lt (Nat.succ_pos M)).mpr (by omega))] at hval
    exact (Nat.factorial_pos _).ne' hval
  rw [h1, hv1] at h2
  rw [hv2] at h2
  exact one_ne_zero h2

end QPCF
