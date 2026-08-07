import Gamma.Main
import Beta.Main

/-! # γ₄: endpoint identifications and functoriality -/

namespace QPCF.Gamma

open Filter Topology Set
open scoped LaurentSeries

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Along a sufficiently fine factorial residue class, an eventually periodic set
is eventually either always true or always false. -/
theorem eventuallyPeriodic_thread_dichotomy (S : Set ℕ) (hS : EventuallyPeriodic S)
    (t : QPCF.ZHat) :
    (∃ M N : ℕ, {n | N ≤ n} ∩ QPCF.ThreadClass t M ⊆ S) ∨
    (∃ M N : ℕ, {n | N ≤ n} ∩ QPCF.ThreadClass t M ⊆ Sᶜ) := by
  -- Extract the periodicity data from hS
  obtain ⟨χ, hS_eq, N₀, p, hp, hperiod⟩ := hS
  -- Choose M = p, so all thread elements are congruent mod p
  let M := p
  have hMp : p ∣ M.factorial := Nat.dvd_factorial hp le_rfl
  -- Let a be the residue of t modulo p
  let a := (QPCF.ZHat.proj p t).val % p
  -- Find r ≥ N₀ with r ≡ a (mod p)
  -- We use r = a if a ≥ N₀, else r = a + ((N₀ - a + p - 1) / p) * p
  let m := if a < N₀ then (N₀ - a + p - 1) / p else 0
  let r := a + m * p
  have hr_ge : N₀ ≤ r := by
    simp only [r, m]
    split_ifs with h
    · have h₁ : N₀ - a > 0 := by omega
      have h₂ : (N₀ - a + p - 1) / p * p ≥ N₀ - a := by
        have h := Nat.div_add_mod (N₀ - a + p - 1) p
        have hm := Nat.mod_lt (N₀ - a + p - 1) hp
        have hle : N₀ - a + p - 1 ≥ p := by omega
        have key : p * ((N₀ - a + p - 1) / p) + (N₀ - a + p - 1) % p = N₀ - a + p - 1 := h
        have hbound : (N₀ - a + p - 1) % p ≤ p - 1 := Nat.le_sub_one_of_lt hm
        -- From key: p * q + r = N₀ - a + p - 1, with 0 ≤ r ≤ p - 1
        -- So p * q = N₀ - a + p - 1 - r ≥ N₀ - a + p - 1 - (p - 1) = N₀ - a
        calc (N₀ - a + p - 1) / p * p 
            = p * ((N₀ - a + p - 1) / p) := by ring
          _ = N₀ - a + p - 1 - (N₀ - a + p - 1) % p := by omega
          _ ≥ N₀ - a + p - 1 - (p - 1) := by omega
          _ = N₀ - a := by omega
      omega
    · simpa using h
  have hr_cong : r ≡ a [MOD p] := by
    show (a + m * p) % p = a % p
    simp [Nat.add_mul_mod_self_right]
  by_cases hr : χ r = true
  · -- Case: χ r = true, so eventually all thread elements are in S
    left
    use M, r
    intro n hn
    obtain ⟨hn, hn_mem⟩ := hn
    -- n is in the thread, so n ≡ a (mod p)
    have hn_cong : n ≡ a [MOD p] := by
      have h1 := threadClass_modEq_proj_val t M p hMp hn_mem
      have h2 : (QPCF.ZHat.proj M t).val ≡ (QPCF.ZHat.proj p t).val [MOD p] := by
        have hfac : (QPCF.ZHat.proj M t).val % p.factorial =
            (QPCF.ZHat.proj p t).val % p.factorial := by
          erw [← ZMod.natCast_eq_natCast_iff']
        exact Nat.ModEq.of_dvd (Nat.dvd_factorial hp le_rfl) hfac
      calc n ≡ (QPCF.ZHat.proj M t).val [MOD p] := h1
        _ ≡ (QPCF.ZHat.proj p t).val [MOD p] := h2
        _ ≡ a [MOD p] := Nat.mod_modEq _ _ |> Eq.symm
    -- n ≥ r, and r ≡ a (mod p), so n ≡ r (mod p)
    have hn_r_cong : n ≡ r [MOD p] := hn_cong.trans hr_cong.symm
    -- χ n = χ r = true because n ≡ r (mod p) and n, r ≥ N₀
    have hχn : χ n = true := by
      have hdiv : p ∣ (n - r) := by
        have hmod : (n - r) % p = 0 := by
          have h1 : n % p = r % p := hn_r_cong
          have h2 : r ≤ n := hn
          exact Nat.sub_mod_eq_zero_of_mod_eq h1
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨k, hk⟩ := hdiv
      have hn_eq : n = r + k * p := by
        have hkp : p * k = k * p := mul_comm p k
        linarith [Nat.sub_add_cancel hn, hk ▸ hkp]
      subst hn_eq
      have hχ_period : ∀ j, N₀ ≤ r + j * p → χ (r + j * p) = χ r := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          rw [Nat.succ_mul, ← add_assoc]
          exact hperiod (r + j * p) (by omega) ▸ ih (by omega)
      exact hχ_period k (by omega) ▸ hr
    rw [hS_eq]
    exact hχn
  · -- Case: χ r ≠ true, so eventually all thread elements are not in S
    right
    use M, r
    intro n hn
    obtain ⟨hn, hn_mem⟩ := hn
    have hn_cong : n ≡ a [MOD p] := by
      have h1 := threadClass_modEq_proj_val t M p hMp hn_mem
      have h2 : (QPCF.ZHat.proj M t).val ≡ (QPCF.ZHat.proj p t).val [MOD p] := by
        have hfac : (QPCF.ZHat.proj M t).val % p.factorial =
            (QPCF.ZHat.proj p t).val % p.factorial := by
          erw [← ZMod.natCast_eq_natCast_iff']
        exact Nat.ModEq.of_dvd (Nat.dvd_factorial hp le_rfl) hfac
      calc n ≡ (QPCF.ZHat.proj M t).val [MOD p] := h1
        _ ≡ (QPCF.ZHat.proj p t).val [MOD p] := h2
        _ ≡ a [MOD p] := Nat.mod_modEq _ _ |> Eq.symm
    have hn_r_cong : n ≡ r [MOD p] := hn_cong.trans hr_cong.symm
    have hχn : χ n ≠ true := by
      have hdiv : p ∣ (n - r) := by
        have hmod : (n - r) % p = 0 := by
          have h1 : n % p = r % p := hn_r_cong
          exact Nat.sub_mod_eq_zero_of_mod_eq h1
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨k, hk⟩ := hdiv
      have hn_eq : n = r + k * p := by
        have hkp : p * k = k * p := mul_comm p k
        linarith [Nat.sub_add_cancel hn, hk ▸ hkp]
      subst hn_eq
      have hχ_period : ∀ j, N₀ ≤ r + j * p → χ (r + j * p) = χ r := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          rw [Nat.succ_mul, ← add_assoc]
          exact hperiod (r + j * p) (by omega) ▸ ih (by omega)
      rw [hχ_period k (by omega)]
      exact hr
    rw [hS_eq]
    exact hχn

/-- The free `EP`-ultrafilter generated by the residue classes of a thread. -/
noncomputable def gammaUltrafilterOfThread (t : QPCF.ZHat) : gammaRemainder EP := by
  let Mem : BSet EP → Prop := fun S =>
    ∃ M N : ℕ, {n | N ≤ n} ∩ QPCF.ThreadClass t M ⊆ S.1
  refine ⟨{
    Mem := Mem
    empty_not_mem := ?_
    inter_mem := ?_
    superset_mem := ?_
    decisive := ?_ }, ?_⟩
  · rintro ⟨M, N, h⟩
    have hf := QPCF.ZHat.frequently_ofNat_proj t M
    rw [Filter.frequently_atTop] at hf
    obtain ⟨n, hnN, hncl⟩ := hf N
    exact h ⟨hnN, hncl⟩
  · rintro S T ⟨M, N, hS⟩ ⟨M', N', hT⟩
    refine ⟨max M M', max N N', ?_⟩
    rintro n ⟨hnN, hncl⟩
    refine ⟨hS ⟨(le_max_left N N').trans hnN, ?_⟩,
      hT ⟨(le_max_right N N').trans hnN, ?_⟩⟩
    · exact QPCF.ThreadClass.antitone t (le_max_left M M') hncl
    · exact QPCF.ThreadClass.antitone t (le_max_right M M') hncl
  · intro S T hST
    rintro ⟨M, N, h⟩
    exact ⟨M, N, fun n hn => hST (h hn)⟩
  · intro S
    exact eventuallyPeriodic_thread_dichotomy S S.2 t
  · intro S hfin
    obtain ⟨N, hN⟩ := hfin.exists_le
    refine ⟨0, N + 1, ?_⟩
    rintro n ⟨hn, -⟩
    change N + 1 ≤ n at hn
    by_contra hnS
    exact (Nat.not_succ_le_self N) (hn.trans (hN n hnS))

/-- The generated ultrafilter contains every residue class selected by its thread. -/
theorem gammaUltrafilterOfThread_threadClass_mem (t : QPCF.ZHat) (M : ℕ) :
    (gammaUltrafilterOfThread t).1.Mem
      ⟨QPCF.ThreadClass t M,
        (gammaResidueClass EP M (QPCF.ZHat.proj M t)).2⟩ := by
  change ∃ M' N : ℕ, {n | N ≤ n} ∩ QPCF.ThreadClass t M' ⊆
    QPCF.ThreadClass t M
  exact ⟨M, 0, fun _ hn => hn.2⟩

/-- Selecting residues from the generated ultrafilter recovers the thread. -/
theorem gammaThreadOf_gammaUltrafilterOfThread (t : QPCF.ZHat) :
    gammaThreadOf EP (gammaUltrafilterOfThread t) = t := by
  apply Subtype.ext
  funext M
  exact (gammaSelectedResidue_unique EP (gammaUltrafilterOfThread t) M
    (QPCF.ZHat.proj M t) (gammaUltrafilterOfThread_threadClass_mem t M)).symm

/-- An `EP`-ultrafilter is recovered from the thread it selects. -/
theorem gammaUltrafilterOfThread_gammaThreadOf (U : gammaRemainder EP) :
    gammaUltrafilterOfThread (gammaThreadOf EP U) = U := by
  apply Subtype.ext
  apply GammaUltrafilter.ext
  intro S
  constructor
  · rintro ⟨M, N, hsub⟩
    have hfin : ({n : ℕ | N ≤ n}ᶜ).Finite := by
      simpa only [compl_setOf, not_le] using Set.finite_Iio N
    let T : BSet EP := ⟨{n | N ≤ n}, cofinite_mem EP hfin⟩
    have hT : U.1.Mem T := U.2 T hfin
    have hi := U.1.inter_mem hT (threadClass_gammaThreadOf_mem EP U M)
    exact U.1.superset_mem hsub hi
  · intro hS
    rcases eventuallyPeriodic_thread_dichotomy S.1 S.2 (gammaThreadOf EP U) with h | h
    · exact h
    · obtain ⟨M, N, hsub⟩ := h
      exfalso
      have hfin : ({n : ℕ | N ≤ n}ᶜ).Finite := by
        simpa only [compl_setOf, not_le] using Set.finite_Iio N
      let T : BSet EP := ⟨{n | N ≤ n}, cofinite_mem EP hfin⟩
      have hT : U.1.Mem T := U.2 T hfin
      have hi := U.1.inter_mem hT (threadClass_gammaThreadOf_mem EP U M)
      have hc : U.1.Mem ⟨S.1ᶜ, EP.compl_mem S.2⟩ := U.1.superset_mem hsub hi
      exact U.1.empty_not_mem (by simpa using U.1.inter_mem hS hc)

/-- Bottom endpoint identification: the free spectrum of eventually periodic sets
is the profinite completion of `ℤ`. -/
noncomputable def gammaEP_equiv : gammaRemainder EP ≃ QPCF.ZHat where
  toFun := gammaThreadOf EP
  invFun := gammaUltrafilterOfThread
  left_inv := gammaUltrafilterOfThread_gammaThreadOf
  right_inv := gammaThreadOf_gammaUltrafilterOfThread

/-- Bottom endpoint identification: the free `EP` spectrum is homeomorphic to `Ẑ`. -/
noncomputable def gammaEP_homeo : gammaRemainder EP ≃ₜ QPCF.ZHat :=
  Continuous.homeoOfEquivCompactToT2 (f := gammaEP_equiv)
    (continuous_gammaThreadOf EP)

/-- The ordinary filter underlying a top-level γ-ultrafilter. -/
def gammaTopFilter (U : gammaRemainder (⊤ : GoverningStructure)) : Filter ℕ where
  sets := {S | U.1.Mem ⟨S, mem_top S⟩}
  univ_sets := U.1.univ_mem
  sets_of_superset hS hST := U.1.superset_mem hST hS
  inter_sets hS hT := U.1.inter_mem hS hT

noncomputable def gammaTopUltrafilter (U : gammaRemainder (⊤ : GoverningStructure)) : Ultrafilter ℕ where
  toFilter := gammaTopFilter U
  neBot' := ⟨by
    intro h
    apply U.1.empty_not_mem
    have : (∅ : Set ℕ) ∈ gammaTopFilter U := h ▸ Filter.mem_bot
    exact this⟩
  le_of_le := by
    intro G hG hGF S hS
    change U.1.Mem ⟨S, mem_top S⟩
    by_contra hnot
    have hc : U.1.Mem ⟨Sᶜ, mem_top Sᶜ⟩ := U.1.decisive ⟨S, mem_top S⟩ |>.resolve_left hnot
    have hcG : Sᶜ ∈ G := hGF hc
    exact hG.ne (Filter.empty_mem_iff_bot.mp (by simpa using G.inter_mem hS hcG))

noncomputable def gammaTopToBeta (U : gammaRemainder (⊤ : GoverningStructure)) : QPCF.Beta.Remainder := by
  refine ⟨gammaTopUltrafilter U, ?_⟩
  intro S hS
  exact U.2 ⟨S, mem_top S⟩ (Filter.mem_cofinite.mp hS)

noncomputable def betaToGammaTop (U : QPCF.Beta.Remainder) : gammaRemainder (⊤ : GoverningStructure) := by
  let G : GammaUltrafilter (⊤ : GoverningStructure) := {
    Mem := fun S => S.1 ∈ U.1
    empty_not_mem := U.1.empty_notMem
    inter_mem := fun hS hT => U.1.inter_mem hS hT
    superset_mem := fun hST hS => Filter.mem_of_superset hS hST
    decisive := fun S => U.1.mem_or_compl_mem S.1 }
  refine ⟨G, ?_⟩
  intro S hS
  exact U.2 (Filter.mem_cofinite.mpr hS)

theorem gammaTop_left_inv (U : gammaRemainder (⊤ : GoverningStructure)) : betaToGammaTop (gammaTopToBeta U) = U := by
  apply Subtype.ext
  apply GammaUltrafilter.ext
  intro S
  change U.1.Mem ⟨S.1, mem_top S.1⟩ ↔ U.1.Mem S
  exact Iff.rfl

theorem gammaTop_right_inv (U : QPCF.Beta.Remainder) : gammaTopToBeta (betaToGammaTop U) = U := by
  apply Subtype.ext
  apply Ultrafilter.ext
  intro S
  change S ∈ U.1 ↔ S ∈ U.1
  rfl

/-- The top-level γ-spectrum and the Stone–Čech remainder have the same points. -/
noncomputable def gammaTop_equiv :
    gammaRemainder (⊤ : GoverningStructure) ≃ QPCF.Beta.Remainder where
  toFun := gammaTopToBeta
  invFun := betaToGammaTop
  left_inv := gammaTop_left_inv
  right_inv := gammaTop_right_inv

/-- The top endpoint identification. -/
noncomputable def gammaTop_homeo :
    gammaRemainder (⊤ : GoverningStructure) ≃ₜ QPCF.Beta.Remainder := by
  apply Continuous.homeoOfEquivCompactToT2 (f := gammaTop_equiv)
  apply (ultrafilterBasis_is_basis.induced
    (fun U : QPCF.Beta.Remainder => U.1)).continuous_iff.mpr
  rintro s ⟨_, ⟨S, rfl⟩, rfl⟩
  change IsOpen {U : gammaRemainder (⊤ : GoverningStructure) |
    U.1.Mem ⟨S, mem_top S⟩}
  exact (basicClopen_isClopen (⊤ : GoverningStructure) ⟨S, mem_top S⟩).isOpen

/-- At the top governing structure, γ-resolution is exactly β-resolution. -/
theorem SGamma_top_eq_SBeta :
    SGamma (⊤ : GoverningStructure) = QPCF.Beta.SBeta := by
  ext a
  constructor
  · intro ha U
    have h := ha (betaToGammaTop U)
    rcases h with h | h
    · left
      rcases h with ⟨P, Q, hQ, h⟩
      refine ⟨P, Q, hQ, ?_⟩
      intro k
      obtain ⟨S, hS, hs⟩ := h k
      exact ⟨S.1, hS, hs⟩
    · right
      constructor
      · intro m
        obtain ⟨S, hS, p, hp⟩ := h.1 m
        exact ⟨S.1, hS, p, hp⟩
      · intro D
        obtain ⟨m, S, hS, p, hp⟩ := h.2 D
        exact ⟨m, S.1, hS, p, hp⟩
  · intro ha U
    have h := ha (gammaTopToBeta U)
    rcases h with h | h
    · left
      rcases h with ⟨P, Q, hQ, h⟩
      refine ⟨P, Q, hQ, ?_⟩
      intro k
      obtain ⟨S, hS, hs⟩ := h k
      exact ⟨⟨S, mem_top S⟩, hS, hs⟩
    · right
      constructor
      · intro m
        obtain ⟨S, hS, p, hp⟩ := h.1 m
        exact ⟨⟨S, mem_top S⟩, hS, p, hp⟩
      · intro D
        obtain ⟨m, S, hS, p, hp⟩ := h.2 D
        exact ⟨m, ⟨S, mem_top S⟩, hS, p, hp⟩

/-! ### Bookkeeping and the arm-by-arm transfer for the bottom identification -/

/-- Membership in the thread-generated ultrafilter is definitionally the existence
of a contained class-tail. -/
theorem mem_gammaUltrafilterOfThread (t : QPCF.ZHat) (S : BSet EP) :
    (gammaUltrafilterOfThread t).1.Mem S ↔
      ∃ M N : ℕ, {n | N ≤ n} ∩ QPCF.ThreadClass t M ⊆ S.1 :=
  Iff.rfl

/-- The class-tail `ThreadClass t M ∩ [N,∞)` bundled as an `EP`-set. -/
def threadClassTailB (t : QPCF.ZHat) (M N : ℕ) : BSet EP :=
  ⟨QPCF.ThreadClass t M ∩ {n : ℕ | N ≤ n},
    EP.inter_mem (gammaResidueClass EP M (QPCF.ZHat.proj M t)).2 (bsetTail EP N).2⟩

/-- Every thread-tail of the thread selected by `U` belongs to `U`. -/
theorem mem_threadClassTailB (U : gammaRemainder EP) (M N : ℕ) :
    U.1.Mem (threadClassTailB (gammaThreadOf EP U) M N) :=
  U.1.inter_mem (threadClass_gammaThreadOf_mem EP U M) (mem_bsetTail EP U N)

/-- Finite-difference core: a `ℚ`-polynomial that is integer-valued at every
natural number `≥ K₀` is integer-valued at every natural number.  The
`(natDegree+1)`-th forward difference vanishes, so each value is an explicit
integer combination of the `natDegree+1` values above it; downward strong
induction closes the gap below `K₀`. -/
theorem poly_intVal_cofinite (q : Polynomial ℚ) (K₀ : ℕ)
    (h : ∀ k : ℕ, K₀ ≤ k → ∃ z : ℤ, q.eval (k : ℚ) = (z : ℚ)) :
    ∀ k : ℕ, ∃ z : ℤ, q.eval (k : ℚ) = (z : ℚ) := by
  -- `f k = q.eval k`; the `(D+1)`-th forward difference of a degree-`D` polynomial
  -- vanishes, expressing `f k` as an integer combination of `f (k+1), …, f (k+D+1)`;
  -- downward strong induction on the gap `K₀ - k` then propagates integrality.
  classical
  set S : Subring ℚ := (Int.castRingHom ℚ).range with hS
  have hmemS : ∀ x : ℚ, x ∈ S ↔ ∃ z : ℤ, x = (z : ℚ) := by
    intro x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  have hsmul : ∀ (m : ℤ) (x : ℚ), x ∈ S → m • x ∈ S := by
    intro m x hx
    have : m • x = (Int.castRingHom ℚ m) * x := by simp [zsmul_eq_mul]
    rw [this]; exact S.mul_mem ⟨m, rfl⟩ hx
  set f : ℚ → ℚ := fun x => q.eval x with hf
  set D := q.natDegree with hD
  have hzero : (fwdDiff (1:ℚ))^[D+1] f = 0 := by
    simpa [hf, hD] using Polynomial.fwdDiff_iter_degree_add_one_eq_zero q
  set c : ℕ → ℤ := fun i => (-1:ℤ)^(D+1-i) * ((D+1).choose i : ℤ) with hc
  have hc0 : c 0 = (-1:ℤ)^(D+1) := by simp [hc]
  have hc0sq : c 0 * c 0 = 1 := by
    rw [hc0, ← pow_add]; exact Even.neg_one_pow ⟨D+1, rfl⟩
  have hval : ∀ k0 : ℕ, f k0 = - ∑ i ∈ (Finset.range (D+2)).erase 0,
      (c 0 * c i) • f ((k0 + i : ℕ) : ℚ) := by
    intro k0
    have hsum := fwdDiff_iter_eq_sum_shift (1:ℚ) f (D+1) (k0:ℚ)
    rw [show ((fwdDiff (1:ℚ))^[D+1] f (k0:ℚ)) = (0:ℚ) by rw [hzero]; rfl] at hsum
    have hshift : ∀ i ∈ Finset.range (D+2),
        (c i) • f ((k0:ℚ) + i • (1:ℚ)) = (c i) • f ((k0 + i : ℕ):ℚ) := by
      intro i _; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hshift] at hsum
    have h0mem : (0:ℕ) ∈ Finset.range (D+2) := by simp
    rw [← Finset.add_sum_erase _ _ h0mem] at hsum
    have hk00 : ((k0 + 0 : ℕ):ℚ) = (k0:ℚ) := by push_cast; ring
    rw [hk00] at hsum
    have h2 := congrArg (fun x => (c 0) • x) hsum
    simp only [smul_zero, smul_add, smul_smul, hc0sq, one_smul, Finset.smul_sum] at h2
    linear_combination -h2
  have key : ∀ k0 : ℕ,
      (∀ i ∈ (Finset.range (D+2)).erase 0, f ((k0+i:ℕ):ℚ) ∈ S) → f (k0:ℚ) ∈ S := by
    intro k0 hmem
    rw [hval k0]
    refine S.neg_mem (S.sum_mem ?_)
    intro i hi
    exact hsmul _ _ (hmem i hi)
  have main : ∀ g k0 : ℕ, K₀ - k0 = g → f (k0:ℚ) ∈ S := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro k0 hg
      by_cases hk : K₀ ≤ k0
      · obtain ⟨z, hz⟩ := h k0 hk
        exact (hmemS _).2 ⟨z, by simpa [hf] using hz⟩
      · push_neg at hk
        apply key k0
        intro i hi
        have hi1 : 1 ≤ i := by
          rcases Finset.mem_erase.mp hi with ⟨hi0, _⟩; omega
        exact ih (K₀ - (k0+i)) (by omega) (k0+i) rfl
  intro k0
  obtain ⟨z, hz⟩ := (hmemS _).1 (main (K₀ - k0) k0 rfl)
  exact ⟨z, by simpa [hf] using hz⟩

/-- A rational polynomial that is integer-valued on a tail of a factorial thread
class is integer-valued on the whole class: `ThreadClass t M` is an arithmetic
progression, and a `ℚ`-polynomial integer-valued on a tail of an arithmetic
progression is integer-valued on the whole progression. -/
theorem armA_intVal_propagate (t : QPCF.ZHat) (M N : ℕ) (p : Polynomial ℚ)
    (h : ∀ n : ℕ, n ∈ QPCF.ThreadClass t M → N ≤ n → ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ)) :
    ∀ n : ℕ, n ∈ QPCF.ThreadClass t M → ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) := by
  set d := M.factorial with hd_def
  have hd : 0 < d := Nat.factorial_pos M
  haveI : NeZero d := ⟨hd.ne'⟩
  have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  set r := (QPCF.ZHat.proj M t).val with hr_def
  have hrlt : r < d := by rw [hr_def]; exact ZMod.val_lt _
  -- membership in the thread class is exactly the residue condition `n % d = r`
  have hmem : ∀ n : ℕ, n ∈ QPCF.ThreadClass t M ↔ n % d = r % d := by
    intro n
    constructor
    · intro hn
      have := QPCF.threadClass_modEq_proj_val t M d (dvd_refl _) hn
      simpa [Nat.ModEq, hr_def] using this
    · intro hn
      show QPCF.ZHat.proj M (QPCF.ZHat.ofNat n) = QPCF.ZHat.proj M t
      rw [QPCF.ZHat.proj_ofNat]
      have : (n : ZMod d) = ((QPCF.ZHat.proj M t).val : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff]
        simpa [Nat.ModEq, hr_def] using hn
      rw [this]
      exact ZMod.natCast_zmod_val (QPCF.ZHat.proj M t)
  -- the shifted polynomial `q(X) = p(r + d·X)`
  set q : Polynomial ℚ :=
    p.comp (Polynomial.C (r : ℚ) + Polynomial.C (d : ℚ) * Polynomial.X) with hq_def
  have hq_eval : ∀ k : ℕ, q.eval (k : ℚ) = p.eval ((r + d * k : ℕ) : ℚ) := by
    intro k
    simp only [hq_def, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring_nf
  -- every class member has the form `r + d·k`
  have hform : ∀ n : ℕ, n ∈ QPCF.ThreadClass t M → n = r + d * (n / d) := by
    intro n hn
    have hnmod : n % d = r := by
      have h2 := (hmem n).1 hn
      rwa [Nat.mod_eq_of_lt hrlt] at h2
    calc n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      _ = r + d * (n / d) := by rw [hnmod]; ring
  -- `q` is integer-valued cofinitely
  have hqcof : ∀ k : ℕ, N ≤ k → ∃ z : ℤ, q.eval (k : ℚ) = (z : ℚ) := by
    intro k hk
    rw [hq_eval]
    have hmemk : (r + d * k) ∈ QPCF.ThreadClass t M := by
      rw [hmem]
      simp [Nat.add_mul_mod_self_left]
    exact h (r + d * k) hmemk (by nlinarith [Nat.zero_le (r), Nat.one_le_iff_ne_zero.mpr hd.ne'])
  -- propagate to all of `q`, then transfer back
  have hqall := poly_intVal_cofinite q N hqcof
  intro n hn
  rw [hform n hn, ← hq_eval]
  exact hqall (n / d)

/-- Direction 2 (easy): thread-resolution everywhere gives γ/`EP`-resolution
everywhere.  Every certified thread arm is repackaged on the class-tail witness. -/
theorem SCF_subset_SGamma_EP : QPCF.SCF_TR' ⊆ SGamma EP := by
  intro a hcf U
  set t := gammaThreadOf EP U with htdef
  have ht := hcf t
  rcases ht with hB | ⟨hA, hC⟩
  · -- arm B: the class-tail is the γ witness
    left
    obtain ⟨P, Q, hQ, hk⟩ := hB
    refine ⟨P, Q, hQ, fun k => ?_⟩
    obtain ⟨M, hM⟩ := hk k
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
    refine ⟨threadClassTailB t M N, mem_threadClassTailB U M N, ?_⟩
    filter_upwards with n
    rintro ⟨hncls, hnN⟩
    exact hN n hnN hncls
  · right
    refine ⟨fun m => ?_, ?_⟩
    · -- arm A at depth m
      obtain ⟨M, p, htrack, hint, hpos⟩ := hA m
      have hcomb : ∀ᶠ n in atTop,
          (∀ j : Fin (m + 1), n ∈ QPCF.ThreadClass t M →
            QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
          (∀ j : Fin (m + 1), 1 ≤ j.1 → n ∈ QPCF.ThreadClass t M →
            1 ≤ (p j).eval (n : ℚ)) := by
        refine (Filter.eventually_all.2 htrack).and (Filter.eventually_all.2 ?_)
        intro j
        by_cases hj : 1 ≤ j.1
        · filter_upwards [hpos j hj] with n hn _; exact hn
        · exact Filter.Eventually.of_forall (fun n hcon => absurd hcon hj)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomb
      refine ⟨threadClassTailB t M N, mem_threadClassTailB U M N, p, ?_, ?_, ?_⟩
      · intro j
        filter_upwards with n
        rintro ⟨hncls, hnN⟩
        exact (hN n hnN).1 j hncls
      · intro j n hnS hn1
        exact hint j n hn1 hnS.1
      · intro j hj
        filter_upwards with n
        rintro ⟨hncls, hnN⟩
        exact (hN n hnN).2 j hj hncls
    · -- condition (C)
      intro D
      obtain ⟨m, M, p, htrack, hint, hpos, hdeg⟩ := hC D
      have hcomb : ∀ᶠ n in atTop,
          (∀ j : Fin (m + 1), n ∈ QPCF.ThreadClass t M →
            QPCF.realPQ j.1 (a n) = (((p j).eval (n : ℚ) : ℚ) : ℝ)) ∧
          (∀ j : Fin (m + 1), 1 ≤ j.1 → n ∈ QPCF.ThreadClass t M →
            1 ≤ (p j).eval (n : ℚ)) := by
        refine (Filter.eventually_all.2 htrack).and (Filter.eventually_all.2 ?_)
        intro j
        by_cases hj : 1 ≤ j.1
        · filter_upwards [hpos j hj] with n hn _; exact hn
        · exact Filter.Eventually.of_forall (fun n hcon => absurd hcon hj)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomb
      refine ⟨m, threadClassTailB t M N, mem_threadClassTailB U M N, p, ?_, ?_, ?_, hdeg⟩
      · intro j
        filter_upwards with n
        rintro ⟨hncls, hnN⟩
        exact (hN n hnN).1 j hncls
      · intro j n hnS hn1
        exact hint j n hn1 hnS.1
      · intro j hj
        filter_upwards with n
        rintro ⟨hncls, hnN⟩
        exact (hN n hnN).2 j hj hncls

/-- Direction 1 (the mathematical direction): γ/`EP`-resolution everywhere gives
thread-resolution everywhere.  Each γ witness restricts to a class-tail; the
integrality clause is raised to the whole class by `armA_intVal_propagate`. -/
theorem SGamma_EP_subset_SCF : SGamma EP ⊆ QPCF.SCF_TR' := by
  intro a hγ t
  have hres := hγ (gammaUltrafilterOfThread t)
  rcases hres with hB | ⟨hA, hC⟩
  · -- arm B transports
    left
    obtain ⟨P, Q, hQ, hk⟩ := hB
    refine ⟨P, Q, hQ, fun k => ?_⟩
    obtain ⟨S, hSmem, hbound⟩ := hk k
    obtain ⟨M, N, hsub⟩ := (mem_gammaUltrafilterOfThread t S).1 hSmem
    refine ⟨M, ?_⟩
    filter_upwards [hbound, Filter.eventually_ge_atTop N] with n hn hnN
    intro hncls
    exact hn (hsub ⟨hnN, hncls⟩)
  · right
    refine ⟨fun m => ?_, ?_⟩
    · -- arm A at depth m, with class-level integrality propagation
      obtain ⟨S, hSmem, p, htrack, hint, hpos⟩ := hA m
      obtain ⟨M, N, hsub⟩ := (mem_gammaUltrafilterOfThread t S).1 hSmem
      refine ⟨M, p, ?_, ?_, ?_⟩
      · intro j
        filter_upwards [htrack j, Filter.eventually_ge_atTop N] with n hn hnN
        intro hncls
        exact hn (hsub ⟨hnN, hncls⟩)
      · intro j n hn1 hncls
        have htail : ∀ n' : ℕ, n' ∈ QPCF.ThreadClass t M → max N 1 ≤ n' →
            ∃ z : ℤ, (p j).eval (n' : ℚ) = (z : ℚ) := by
          intro n' hn'cls hn'
          exact hint j n' (hsub ⟨(le_max_left N 1).trans hn', hn'cls⟩)
            (le_trans (le_max_right N 1) hn')
        exact armA_intVal_propagate t M (max N 1) (p j) htail n hncls
      · intro j hj
        filter_upwards [hpos j hj, Filter.eventually_ge_atTop N] with n hn hnN
        intro hncls
        exact hn (hsub ⟨hnN, hncls⟩)
    · -- condition (C): same transfer, degree sum carried verbatim
      intro D
      obtain ⟨m, S, hSmem, p, htrack, hint, hpos, hdeg⟩ := hC D
      obtain ⟨M, N, hsub⟩ := (mem_gammaUltrafilterOfThread t S).1 hSmem
      refine ⟨m, M, p, ?_, ?_, ?_, hdeg⟩
      · intro j
        filter_upwards [htrack j, Filter.eventually_ge_atTop N] with n hn hnN
        intro hncls
        exact hn (hsub ⟨hnN, hncls⟩)
      · intro j n hn1 hncls
        have htail : ∀ n' : ℕ, n' ∈ QPCF.ThreadClass t M → max N 1 ≤ n' →
            ∃ z : ℤ, (p j).eval (n' : ℚ) = (z : ℚ) := by
          intro n' hn'cls hn'
          exact hint j n' (hsub ⟨(le_max_left N 1).trans hn', hn'cls⟩)
            (le_trans (le_max_right N 1) hn')
        exact armA_intVal_propagate t M (max N 1) (p j) htail n hncls
      · intro j hj
        filter_upwards [hpos j hj, Filter.eventually_ge_atTop N] with n hn hnN
        intro hncls
        exact hn (hsub ⟨hnN, hncls⟩)

/-- Bottom stratum identification.  This is the unique γ₄ site where eventual-periodic
resolution witnesses are converted to, and recovered from, factorial thread classes. -/
theorem SGamma_EP_eq_SCF : SGamma EP = QPCF.SCF_TR' :=
  Set.Subset.antisymm SGamma_EP_subset_SCF SCF_subset_SGamma_EP

/-- The bottom identification on literal sequence subrings. -/
noncomputable def gammaEPSubringEquiv :
    SGammaSubring EP ≃+* QPCF.govGenSubring :=
  RingEquiv.ofBijective (Subring.inclusion (by
    intro a ha
    have hgamma : a ∈ SGamma EP := by simpa [SGammaSubring] using ha
    have hscf : a ∈ QPCF.SCF_TR' := SGamma_EP_eq_SCF ▸ hgamma
    show a ∈ (QPCF.govGenSubring : Set (ℕ → ℝ))
    rw [← QPCF.SCF_TR'_eq_govGenSubring]
    exact hscf)) (by
      constructor
      · intro a b h
        apply Subtype.ext
        exact congr_arg (fun z : QPCF.govGenSubring => z.1) h
      · intro b
        refine ⟨⟨b.1, ?_⟩, rfl⟩
        change b.1 ∈ SGamma EP
        rw [SGamma_EP_eq_SCF, QPCF.SCF_TR'_eq_govGenSubring]
        exact b.2)

/-- The top identification on literal sequence subrings. -/
noncomputable def gammaTopSubringEquiv :
    SGammaSubring (⊤ : GoverningStructure) ≃+* QPCF.Beta.SBetaSubring :=
  RingEquiv.ofBijective (Subring.inclusion (by
    intro a ha
    change a ∈ QPCF.Beta.SBeta
    rw [← SGamma_top_eq_SBeta]
    simpa [SGammaSubring] using ha)) (by
      constructor
      · intro a b h
        apply Subtype.ext
        exact congr_arg (fun z : QPCF.Beta.SBetaSubring => z.1) h
      · intro b
        refine ⟨⟨b.1, ?_⟩, rfl⟩
        change b.1 ∈ SGamma (⊤ : GoverningStructure)
        rw [SGamma_top_eq_SBeta]
        simpa [QPCF.Beta.SBetaSubring] using b.2)

/-- Restriction of spectra is continuous. -/
theorem continuous_gammaRestrict {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') : Continuous (restrict h) := by
  apply (basicClopen_basis B).continuous_iff.mpr
  rintro s ⟨S, rfl⟩
  change IsOpen (basicClopen B' ⟨S.1, h S.1 S.2⟩)
  exact (basicClopen_isClopen B' ⟨S.1, h S.1 S.2⟩).isOpen

/-- The continuous restriction map attached to an inclusion of governing structures. -/
def gammaRestrict {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') : C(gammaRemainder B', gammaRemainder B) :=
  ⟨restrict h, continuous_gammaRestrict h⟩

/-- Pullback of Laurent-series families along spectrum restriction. -/
noncomputable def gammaPullback {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B')
    (F : C(gammaRemainder B, ℚ⸨X⸩)) : C(gammaRemainder B', ℚ⸨X⸩) :=
  F.comp (gammaRestrict h)

/-- Governance pulls back under restriction. -/
theorem GovGamma.pullback {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') {F : C(gammaRemainder B, ℚ⸨X⸩)}
    {a : ℕ → ℝ} (hF : GovGamma B F a) : GovGamma B' (gammaPullback h F) a := by
  intro U N
  obtain ⟨C, S, hS, hb⟩ := hF (restrict h U) N
  exact ⟨C, ⟨S.1, h S.1 S.2⟩, hS, hb⟩

/-- Inclusion of continuously governed sequence subrings. -/
noncomputable def gammaGovIncl {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') : SgovGammaSubring B →+* SgovGammaSubring B' :=
  Subring.inclusion (by
    rintro a ⟨F, hF⟩
    exact ⟨gammaPullback h F, hF.pullback h⟩)

/-- Functoriality square for the governing-family maps. -/
theorem Phi_gamma_natural {B B' : GoverningStructure}
    (h : ∀ S, S ∈ B → S ∈ B') (x : SgovGammaSubring B) :
    Phi_gamma B' (gammaGovIncl h x) = gammaPullback h (Phi_gamma B x) := by
  exact GovGamma.unique B'
    (gammaFamily_spec B' (gammaGovIncl h x))
    ((gammaFamily_spec B x).pullback h)

/-- At `EP ⊆ ⊤`, spectrum restriction is exactly the selected-thread map under
both endpoint identifications. -/
theorem gammaRestrict_EP_top_identifies_threadOf
    (U : gammaRemainder (⊤ : GoverningStructure)) :
    gammaEP_homeo (gammaRestrict (fun S _ => mem_top S) U) =
      QPCF.Beta.threadOf (gammaTop_homeo U) := by
  apply Subtype.ext
  funext M
  change gammaSelectedResidue EP (restrict (fun S _ => mem_top S) U) M =
    QPCF.Beta.selectedResidue (gammaTopToBeta U) M
  symm
  apply gammaSelectedResidue_unique EP _ M
  exact QPCF.Beta.selectedResidue_mem (gammaTopToBeta U) M

/-- The certified β projection map is the `EP ⊆ ⊤` instance of γ restriction. -/
theorem beta_projection_is_gamma_functoriality :
    (∀ U : gammaRemainder (⊤ : GoverningStructure),
      gammaEP_homeo (gammaRestrict (fun S _ => mem_top S) U) =
        QPCF.Beta.threadOf (gammaTop_homeo U)) ∧
    Function.Surjective QPCF.Beta.threadOf :=
  ⟨gammaRestrict_EP_top_identifies_threadOf,
    QPCF.Beta.beta_projection_strict_corollary.1⟩

end QPCF.Gamma
