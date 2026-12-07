import Gamma.CFInterval
import Forward.Part2

/-! # Arm (A) cannot be witnessed at one level for all depths

`fixedLevelSeq n = [0; b₁(n), b₂(n), …]` with `b_j(n) = n + 1` if `j! ∣ n` and `n`
otherwise (`n ≥ 2`).  It lies in the corrected continued-fraction space `S`, with
arm (A) and condition (C) holding at every thread, the level of the witness at depth
`m` being `m`.  At the thread `0`, however, no single level `M` serves depth `M + 2`:
on the class `M! ℕ` the partial quotient `PQ_{M+2}` equals `n + 1` along `(M+2)! ℕ` and
`n` along `(M+1)! + (M+2)! ℕ`, so no polynomial tracks it there
(`armA_fixedLevel_refutation`).

The sequence is built from its partial quotients: a real number with prescribed
partial quotients `c₀; c₁, c₂, …` (`c_j ≥ 2` for `j ≥ 1`) exists by the nested-interval
property (`exists_real_with_pq`).
-/

namespace QPCF

open Filter Topology
open scoped Nat

set_option autoImplicit false

/-! ## Continued fractions with prescribed partial quotients -/

theorem cfE_tail (k : ℕ) : ∀ (a : ℕ → ℤ) (z : ℝ),
    cfE a (k + 1) z = cfE a k ((a k : ℝ) + z⁻¹) := by
  induction k with
  | zero => intro a z; rfl
  | succ k ih =>
    intro a z
    rw [cfE_succ a (k + 1) z, ih (fun i => a (i + 1)) z, cfE_succ a k]

theorem cfE_strictBetween (k : ℕ) : ∀ (a : ℕ → ℤ) (u v w : ℝ),
    (∀ i, 1 ≤ i → i < k → 1 ≤ a i) → (0 < k → 1 ≤ u ∧ 1 ≤ v) →
    StrictBetween u v w → StrictBetween (cfE a k u) (cfE a k v) (cfE a k w) := by
  induction k with
  | zero => intro a u v w _ _ h; exact h
  | succ k ih =>
    intro a u v w ha huv h
    obtain ⟨hu, hv⟩ := huv (Nat.succ_pos k)
    have hw : 1 ≤ w := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ha' : ∀ i < k, 1 ≤ a (i + 1) := fun i hi => ha (i + 1) (by omega) (by omega)
    have hU := cfE_ge_one k (fun i => a (i + 1)) ha' u hu
    have hV := cfE_ge_one k (fun i => a (i + 1)) ha' v hv
    have hW := cfE_ge_one k (fun i => a (i + 1)) ha' w hw
    have hb := ih (fun i => a (i + 1)) u v w (fun i _ hi => ha' i hi) (fun _ => ⟨hu, hv⟩) h
    rw [cfE_succ a k u, cfE_succ a k v, cfE_succ a k w]
    have hUp : (0 : ℝ) < cfE (fun i => a (i + 1)) k u := by linarith
    have hVp : (0 : ℝ) < cfE (fun i => a (i + 1)) k v := by linarith
    have hWp : (0 : ℝ) < cfE (fun i => a (i + 1)) k w := by linarith
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      constructor
      · have := (inv_lt_inv₀ hVp hWp).mpr h2; linarith
      · have := (inv_lt_inv₀ hWp hUp).mpr h1; linarith
    · left
      constructor
      · have := (inv_lt_inv₀ hUp hWp).mpr h2; linarith
      · have := (inv_lt_inv₀ hWp hVp).mpr h1; linarith

theorem strictBetween_of_mem_uIcc {p q r s y : ℝ} (h1 : StrictBetween p q r)
    (h2 : StrictBetween p q s) (hy : y ∈ Set.uIcc r s) : StrictBetween p q y := by
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases Set.mem_uIcc.mp hy with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
    first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)
    | (exfalso; linarith)

theorem mem_uIcc_of_strictBetween {p q y : ℝ} (h : StrictBetween p q y) :
    y ∈ Set.uIcc p q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩)
  · exact Set.mem_uIcc.mpr (Or.inr ⟨h1.le, h2.le⟩)

/-- **Prescribed partial quotients.**  If `c_j ≥ 2` for `j ≥ 1`, some real number has
partial quotients `c₀, c₁, c₂, …`. -/
theorem exists_real_with_pq (c : ℕ → ℤ) (hc : ∀ j, 1 ≤ j → 2 ≤ c j) :
    ∃ x : ℝ, ∀ k, realPQ k x = c k := by
  let J : ℕ → Set ℝ := fun k => Set.uIcc (cfE c k (c k)) (cfE c k ((c k : ℝ) + 1))
  have hcoef : ∀ k, ∀ i, 1 ≤ i → i < k → 1 ≤ c i := fun k i hi _ => by
    have := hc i hi; omega
  have hpos : ∀ k, 0 < k → 1 ≤ (c k : ℝ) ∧ 1 ≤ (c k : ℝ) + 1 := by
    intro k hk
    have : (2 : ℝ) ≤ c k := by exact_mod_cast hc k hk
    constructor <;> linarith
  have hkey : ∀ k, ∀ y ∈ J (k + 1),
      StrictBetween (cfE c k (c k)) (cfE c k ((c k : ℝ) + 1)) y := by
    intro k y hy
    have hc1 : (2 : ℝ) ≤ c (k + 1) := by exact_mod_cast hc (k + 1) (by omega)
    have hin : ∀ z : ℝ, 2 ≤ z →
        StrictBetween (c k : ℝ) ((c k : ℝ) + 1) ((c k : ℝ) + z⁻¹) := by
      intro z hz
      left
      constructor
      · have : 0 < z⁻¹ := inv_pos.mpr (by linarith)
        linarith
      · have : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
    have s1 := cfE_strictBetween k c _ _ _ (hcoef k) (hpos k) (hin _ hc1)
    have s2 := cfE_strictBetween k c _ _ _ (hcoef k) (hpos k) (hin ((c (k + 1) : ℝ) + 1) (by linarith))
    rw [← cfE_tail k c] at s1
    rw [← cfE_tail k c] at s2
    exact strictBetween_of_mem_uIcc s1 s2 hy
  have hsub : ∀ k, J (k + 1) ⊆ J k := fun k y hy => mem_uIcc_of_strictBetween (hkey k y hy)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J hsub
    (fun k => ⟨_, Set.left_mem_uIcc⟩) isCompact_uIcc (fun k => isCompact_uIcc.isClosed)
  rw [Set.mem_iInter] at hx
  refine ⟨x, fun k => ?_⟩
  have hb := hkey k x (hx (k + 1))
  exact (pq_of_between k c (c k) x (hcoef k)
    (fun hk => by have := hc k hk; omega) hb).2

/-! ## The sequence -/

/-- `b_j(n)`: `0` at `j = 0`; `n + 1` if `j! ∣ n`, else `n`. -/
def fcDigit (n j : ℕ) : ℤ := if j = 0 then 0 else (n : ℤ) + (if j ! ∣ n then 1 else 0)

theorem fcDigit_ge (n : ℕ) (hn : 2 ≤ n) : ∀ j, 1 ≤ j → 2 ≤ fcDigit n j := by
  intro j hj
  unfold fcDigit
  rw [if_neg (by omega)]
  split_ifs <;> omega

/-- `[0; b₁(n), b₂(n), …]` for `n ≥ 2`. -/
noncomputable def fixedLevelSeq (n : ℕ) : ℝ :=
  if h : 2 ≤ n then Classical.choose (exists_real_with_pq (fcDigit n) (fcDigit_ge n h)) else 0

theorem fixedLevelSeq_pq (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    realPQ j (fixedLevelSeq n) = fcDigit n j := by
  unfold fixedLevelSeq
  rw [dif_pos hn]
  exact Classical.choose_spec (exists_real_with_pq (fcDigit n) (fcDigit_ge n hn)) j

theorem natCast_zmod_eq_zero_iff_dvd' (n d : ℕ) [NeZero d] : (n : ZMod d) = 0 ↔ d ∣ n := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero] at this
    exact Nat.dvd_of_mod_eq_zero this
  · rintro ⟨q, rfl⟩
    push_cast
    simp

/-- `e_j(t) = 1` if `t ≡ 0 (mod j!)`, else `0`. -/
noncomputable def fcE (t : ZHat) (j : ℕ) : ℚ := if ZHat.proj j t = 0 then 1 else 0

/-- The tracking polynomials `p_j = x + e_j(t)` (`p₀ = 0`). -/
noncomputable def fcPol (t : ZHat) (j : ℕ) : Polynomial ℚ :=
  if j = 0 then 0 else Polynomial.X + Polynomial.C (fcE t j)

theorem fcPol_eval (t : ZHat) (j : ℕ) (x : ℚ) :
    (fcPol t j).eval x = if j = 0 then 0 else x + fcE t j := by
  unfold fcPol
  split_ifs <;> simp

theorem fcPol_natDegree (t : ZHat) (j : ℕ) (hj : j ≠ 0) : (fcPol t j).natDegree = 1 := by
  unfold fcPol
  rw [if_neg hj]
  exact Polynomial.natDegree_X_add_C _

theorem fcE_nonneg (t : ZHat) (j : ℕ) : 0 ≤ fcE t j := by
  unfold fcE; split_ifs <;> norm_num

/-- On the level-`m` class of `t`, divisibility by `j!` (`1 ≤ j ≤ m`) is read off `t`. -/
theorem dvd_iff_of_threadClass (t : ZHat) {m j n : ℕ} (hjm : j ≤ m)
    (hn : n ∈ ThreadClass t m) : j ! ∣ n ↔ ZHat.proj j t = 0 := by
  haveI : NeZero (j !) := ⟨Nat.factorial_ne_zero j⟩
  have hpj : ZHat.proj j (ZHat.ofNat n) = ZHat.proj j t := by
    rw [← ZHat.proj_mono (ZHat.ofNat n) hjm, ← ZHat.proj_mono t hjm]
    exact congrArg _ hn
  rw [← hpj, ZHat.proj_ofNat, natCast_zmod_eq_zero_iff_dvd']

theorem fixedLevelSeq_track (t : ZHat) (m : ℕ) (j : ℕ) (hjm : j ≤ m) (n : ℕ) (hn2 : 2 ≤ n)
    (hn : n ∈ ThreadClass t m) :
    realPQ j (fixedLevelSeq n) = ((((fcPol t j).eval (n : ℚ)) : ℚ) : ℝ) := by
  rw [fixedLevelSeq_pq n hn2, fcPol_eval]
  unfold fcDigit
  by_cases hj : j = 0
  · simp [hj]
  · rw [if_neg hj, if_neg hj]
    unfold fcE
    by_cases hd : j ! ∣ n
    · have ht := (dvd_iff_of_threadClass t hjm hn).mp hd
      simp [hd, ht]
    · have ht : ¬ ZHat.proj j t = 0 := fun h => hd ((dvd_iff_of_threadClass t hjm hn).mpr h)
      rw [if_neg ht, if_neg hd]
      try simp

/-- The arm-(A) data at the thread `t` through depth `m`, on the level-`m` class. -/
theorem fixedLevelSeq_armA_data (t : ZHat) (m : ℕ) :
    (∀ j : Fin (m + 1), ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass t m →
      realPQ j.1 (fixedLevelSeq n) = ((((fcPol t j.1).eval (n : ℚ)) : ℚ) : ℝ)) ∧
    (∀ j : Fin (m + 1), ∀ n : ℕ, 1 ≤ n → n ∈ ThreadClass t m →
      ∃ z : ℤ, (fcPol t j.1).eval (n : ℚ) = (z : ℚ)) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 → ∀ᶠ n : ℕ in atTop,
      n ∈ ThreadClass t m → 1 ≤ (fcPol t j.1).eval (n : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop 2] with n hn hmem
    exact fixedLevelSeq_track t m j.1 (Nat.lt_succ_iff.mp j.2) n hn hmem
  · intro j n _ _
    rw [fcPol_eval]
    by_cases hj : j.1 = 0
    · exact ⟨0, by simp [hj]⟩
    · unfold fcE
      by_cases ht : ZHat.proj j.1 t = 0
      · exact ⟨(n : ℤ) + 1, by simp [hj, ht]⟩
      · exact ⟨(n : ℤ), by rw [if_neg ht]; try simp [hj]⟩
  · intro j hj
    filter_upwards [eventually_ge_atTop 1] with n hn _
    rw [fcPol_eval, if_neg (by omega)]
    have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h2 := fcE_nonneg t j.1
    linarith

/-- **`fixedLevelSeq` lies in `S`**, through arm (A) and (C) at every thread. -/
theorem fixedLevelSeq_mem : fixedLevelSeq ∈ SCF_TR' := by
  intro t
  right
  refine ⟨fun m => ⟨m, fun j => fcPol t j.1, fixedLevelSeq_armA_data t m⟩, ?_⟩
  intro B
  obtain ⟨h1, h2, h3⟩ := fixedLevelSeq_armA_data t B
  refine ⟨B, B, fun j => fcPol t j.1, h1, h2, h3, ?_⟩
  rw [Fin.sum_univ_succ]
  have : ∀ i : Fin B, (fcPol t (Fin.succ i).1).natDegree = 1 :=
    fun i => fcPol_natDegree t _ (by simp)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- **No fixed level.**  `fixedLevelSeq ∈ S` satisfies arm (A) at every thread, but at
the thread `0` no level `M` carries a polynomial tracking `PQ_{M+2}`; so no single
level serves all depths. -/
theorem armA_fixedLevel_refutation :
    fixedLevelSeq ∈ SCF_TR' ∧ (∀ t m, ArmA' fixedLevelSeq t m) ∧
      ∀ M : ℕ, ¬ ∃ p : Polynomial ℚ, ∀ᶠ n : ℕ in atTop, n ∈ ThreadClass 0 M →
        realPQ (M + 2) (fixedLevelSeq n) = (((p.eval (n : ℚ)) : ℚ) : ℝ) := by
  refine ⟨fixedLevelSeq_mem, fun t m => ⟨m, fun j => fcPol t j.1, fixedLevelSeq_armA_data t m⟩,
    ?_⟩
  rintro M ⟨p, hp⟩
  set P : ℕ := M + 2 with hPdef
  have hfac : 0 < P ! := Nat.factorial_pos P
  have hlt : (M + 1)! < P ! := (Nat.factorial_lt (Nat.succ_pos M)).mpr (by omega)
  have hdvdM : M ! ∣ P ! := Nat.factorial_dvd_factorial (by omega)
  have hMfac : M ! ∣ (M + 1)! := Nat.factorial_dvd_factorial (by omega)
  haveI : NeZero (M !) := ⟨Nat.factorial_ne_zero M⟩
  have hmemTC : ∀ n, M ! ∣ n → n ∈ ThreadClass 0 M := by
    intro n hn
    show ZHat.proj M (ZHat.ofNat n) = ZHat.proj M 0
    rw [ZHat.proj_ofNat, map_zero, natCast_zmod_eq_zero_iff_dvd']
    exact hn
  -- the two subclasses and the values of `b_P` there
  have key : ∀ (S : Set ℕ) (δ : ℤ), (∃ᶠ n in atTop, n ∈ S) → (∀ n ∈ S, M ! ∣ n) →
      (∀ n ∈ S, fcDigit n P = (n : ℤ) + δ) → p = Polynomial.X + Polynomial.C (δ : ℚ) := by
    intro S δ hfreq hS hdig
    have hev := hp.and (eventually_ge_atTop 2)
    have hfr := hfreq.and_eventually hev
    have hinf : {n : ℕ | n ∈ S ∧ p.eval (n : ℚ) = (n : ℚ) + δ}.Infinite := by
      apply Nat.frequently_atTop_iff_infinite.mp
      refine hfr.mono fun n ⟨hnS, hn1, hn2⟩ => ⟨hnS, ?_⟩
      have h := hn1 (hmemTC n (hS n hnS))
      rw [fixedLevelSeq_pq n hn2, hdig n hnS] at h
      have h' : (((n : ℤ) + δ : ℤ) : ℝ) = (((p.eval (n : ℚ)) : ℚ) : ℝ) := h
      have h'' : ((((n : ℚ) + δ : ℚ)) : ℝ) = (((p.eval (n : ℚ)) : ℚ) : ℝ) := by
        push_cast at h' ⊢; linarith
      exact (Rat.cast_injective h'').symm
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (hinf.image (f := fun n : ℕ => (n : ℚ)) (fun a _ b _ h => Nat.cast_injective h))
    rintro x ⟨n, ⟨_, hn⟩, rfl⟩
    simp [hn]
  have hp1 : p = Polynomial.X + Polynomial.C ((1 : ℤ) : ℚ) := by
    refine key {n | ∃ j : ℕ, n = (j + 1) * P !} 1 ?_ ?_ ?_
    · refine Filter.frequently_atTop.mpr fun N0 => ⟨(N0 + 1) * P !, ?_, N0, rfl⟩
      exact le_trans (Nat.le_succ N0) (Nat.le_mul_of_pos_right _ hfac)
    · rintro n ⟨j, rfl⟩; exact Dvd.dvd.mul_left hdvdM _
    · rintro n ⟨j, rfl⟩
      unfold fcDigit
      rw [if_neg (by omega), if_pos (Dvd.intro_left _ rfl)]
      try simp
  have hp0 : p = Polynomial.X + Polynomial.C ((0 : ℤ) : ℚ) := by
    refine key {n | ∃ j : ℕ, n = (M + 1)! + (j + 1) * P !} 0 ?_ ?_ ?_
    · refine Filter.frequently_atTop.mpr fun N0 => ⟨(M + 1)! + (N0 + 1) * P !, ?_, N0, rfl⟩
      have := Nat.le_mul_of_pos_right (N0 + 1) hfac
      exact le_trans (le_trans (Nat.le_succ N0) this) (Nat.le_add_left _ _)
    · rintro n ⟨j, rfl⟩; exact Nat.dvd_add hMfac (Dvd.dvd.mul_left hdvdM _)
    · rintro n ⟨j, rfl⟩
      have hnd : ¬ P ! ∣ (M + 1)! + (j + 1) * P ! := by
        intro h
        have h2 : P ! ∣ (M + 1)! := (Nat.dvd_add_left (Dvd.intro_left _ rfl)).mp h
        exact absurd (Nat.le_of_dvd (Nat.factorial_pos _) h2) (not_le.mpr hlt)
      unfold fcDigit
      rw [if_neg (by omega), if_neg hnd]
      try simp
  have := congrArg (Polynomial.eval (0 : ℚ)) (hp1.symm.trans hp0)
  simp at this

end QPCF
