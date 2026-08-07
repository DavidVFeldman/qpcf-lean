import Mathlib

/-! # γ₅ support: finite interval unions, multi-congruence classes, and the
bounded-gaps-beat-squares counting lemma.

These are the general, Beatty-independent ingredients of the density dichotomy
`beatty_nonsquares_infinite`. They know nothing about `√2`, `BeattyCarrier`, or
irrational rotations; they package the Boolean algebra of half-open intervals,
the reduction of a finite conjunction of congruences to a single residue class,
and the elementary fact that a set with bounded gaps meets the non-squares
infinitely (squares are too sparse to contain a length-`G` window forever). -/

namespace QPCF.Gamma.Density

open Set
set_option autoImplicit false

/-! ## The Boolean algebra of finite half-open interval unions -/

/-- `U` is a finite union of half-open real intervals `[a,b)`. This is the
"circle set" datum attached to a Beatty cell. -/
def IsFiniteIcoUnion (U : Set ℝ) : Prop :=
  ∃ L : List (ℝ × ℝ), U = ⋃ p ∈ L, Set.Ico p.1 p.2

theorem isFiniteIcoUnion_union {U V : Set ℝ}
    (hU : IsFiniteIcoUnion U) (hV : IsFiniteIcoUnion V) :
    IsFiniteIcoUnion (U ∪ V) := by
  obtain ⟨L₁, hL₁⟩ := hU
  obtain ⟨L₂, hL₂⟩ := hV
  refine ⟨L₁ ++ L₂, ?_⟩
  rw [hL₁, hL₂]
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
  constructor
  · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, Or.inl hi, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact hi.elim (fun h => Or.inl ⟨i, h, hx⟩) (fun h => Or.inr ⟨i, h, hx⟩)

theorem isFiniteIcoUnion_inter {U V : Set ℝ}
    (hU : IsFiniteIcoUnion U) (hV : IsFiniteIcoUnion V) :
    IsFiniteIcoUnion (U ∩ V) := by
  obtain ⟨LU, hLU⟩ := hU
  obtain ⟨LV, hLV⟩ := hV
  -- The intersection of Ico a b ∩ Ico c d = Ico (max a c) (min b d)
  let pairs := LU.product LV |>.map (fun ⟨p, q⟩ => (max p.1 q.1, min p.2 q.2))
  use pairs
  rw [hLU, hLV]
  trans (⋃ p ∈ LU, ⋃ q ∈ LV, (Ico p.1 p.2 ∩ Ico q.1 q.2))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨p, hp, hxp⟩, ⟨q, hq, hxq⟩⟩
      exact ⟨p, hp, q, hq, ⟨hxp, hxq⟩⟩
    · rintro ⟨p, hp, q, hq, ⟨hxp, hxq⟩⟩
      exact ⟨⟨p, hp, hxp⟩, ⟨q, hq, hxq⟩⟩
  · simp_rw [Set.Ico_inter_Ico]
    ext x
    simp only [Set.mem_iUnion, pairs]
    simp only [List.mem_map]
    aesop

/-- The complement of a finite Ico-union, read on the unit interval `[0,1)`,
is again a finite Ico-union. -/
theorem isFiniteIcoUnion_compl01 {U : Set ℝ} (hU : IsFiniteIcoUnion U) :
    ∃ V, IsFiniteIcoUnion V ∧ ∀ x ∈ Set.Ico (0:ℝ) 1, (x ∈ V ↔ x ∉ U) := by
  obtain ⟨L, hL⟩ := hU
  subst hL
  induction L with
  | nil =>
    use Set.Ico 0 1
    refine ⟨⟨[(0, 1)], by simp⟩, ?_⟩
    simp
  | cons p L' ih =>
    -- Let U₁ = Ico p.1 p.2, U₂ = ⋃ q ∈ L', Ico q.1 q.2
    -- By IH, V₂ is complement of U₂ in [0,1)
    -- We want V = ([0,1) \ U₁) ∩ V₂
    obtain ⟨V₂, hV₂_finite, hV₂⟩ := ih
    -- The set [0,1) \ Ico p.1 p.2 should be a finite Ico-union
    -- It equals ([0, min(p.1, 1)) ∪ [p.2, 1)) intersected with [0,1)
    -- Let's construct the list of intervals for W = [0,1) \ Ico p.1 p.2
    let W : Set ℝ := Set.Ico (0:ℝ) 1 \ Set.Ico p.1 p.2
    -- We'll show W is a finite Ico-union by constructing intervals
    have hW : W = {x | x ∈ Set.Ico 0 1 ∧ x ∉ Set.Ico p.1 p.2} := by
      ext x
      rfl
    -- W = [0,1) \ Ico p.1 p.2 = [0, min(p.1, 1)) ∪ [max(p.2, 0), 1)
    -- Construct the list of intervals
    let intervals : List (ℝ × ℝ) := [
      (0, min p.1 1),
      (max p.2 0, 1)
    ]
    have hW_eq : W = ⋃ q ∈ intervals, Set.Ico q.1 q.2 := by
      apply Set.ext
      intro x
      show x ∈ Set.Ico (0:ℝ) 1 \ Set.Ico p.1 p.2 ↔ x ∈ ⋃ q ∈ [(0, min p.1 1), (max p.2 0, 1)], Set.Ico q.1 q.2
      rw [Set.mem_diff, Set.mem_iUnion]
      simp [List.mem_cons, Set.mem_Ico]
      constructor
      · intro ⟨⟨h0, h1⟩, hxp⟩
        by_cases h : x < p.1
        · refine ⟨0, h0, min p.1 1, Or.inl ⟨rfl, rfl⟩, lt_min h h1⟩
        · have hp1 : p.1 ≤ x := not_lt.mp h
          have hp2 : p.2 ≤ x := hxp hp1
          refine ⟨max p.2 0, max_le hp2 h0, 1, Or.inr ⟨rfl, rfl⟩, h1⟩
      · intro h
        obtain ⟨a, ha, b, hcase, hb'⟩ := h
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨ha, hb'.trans_le (min_le_right _ _)⟩, fun hp1 => False.elim (hb'.not_ge (min_le_left _ _ |>.trans hp1))⟩
        · have : p.2 ≤ x := le_trans (le_max_left _ _) ha
          exact ⟨⟨ha.trans' (le_max_right _ _), hb'⟩, fun _ => this⟩
    have hW_finite : IsFiniteIcoUnion W := ⟨intervals, hW_eq⟩
    -- V = W ∩ V₂
    use W ∩ V₂
    refine ⟨isFiniteIcoUnion_inter hW_finite hV₂_finite, ?_⟩
    intro x hx
    rw [Set.mem_inter_iff, hW, hV₂ x hx]
    simp only [Set.mem_iUnion, List.mem_cons]
    push_neg
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, hp⟩, hL'⟩ i hi
      rcases hi with rfl | hi
      · exact hp
      · exact hL' i hi
    · rintro h
      refine ⟨⟨⟨hx.1, hx.2⟩, h p (Or.inl rfl)⟩, ?_⟩
      intro i hi
      exact h i (Or.inr hi)

/-- The unit circle `[0,1)` is a finite Ico-union. -/
theorem isFiniteIcoUnion_Ico01 : IsFiniteIcoUnion (Set.Ico (0:ℝ) 1) :=
  ⟨[(0, 1)], by simp⟩

/-- A finite Ico-union which meets the open unit interval contains a
nondegenerate open subinterval of `[0,1]`. -/
theorem isFiniteIcoUnion_contains_Ioo {U : Set ℝ} (hU : IsFiniteIcoUnion U)
    (hne : (U ∩ Set.Ioo (0:ℝ) 1).Nonempty) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ Set.Ioo c d ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨L, hL⟩ := hU
  rw [hL] at hx
  simp only [Set.mem_inter_iff] at hx
  have hx1 := hx.1
  have hx2 : x ∈ Set.Ioo (0:ℝ) 1 := hx.2
  simp only [Set.mem_iUnion, mem_sep_iff] at hx1
  obtain ⟨p, hpL, hpx⟩ := hx1
  -- x ∈ Ico p.1 p.2 means p.1 ≤ x < p.2
  -- x ∈ Ioo 0 1 means 0 < x < 1
  have hx_bounds : p.1 ≤ x ∧ x < p.2 := hpx
  have hx'_bounds : (0 : ℝ) < x ∧ x < 1 := hx2
  -- Choose c = max 0 p.1 and d = min 1 p.2
  set c := max 0 p.1 with hc_def
  set d := min 1 p.2 with hd_def
  use c, d
  refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
  · -- c < d: max 0 p.1 < min 1 p.2
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith [hx_bounds.1, hx_bounds.2, hx'_bounds.1, hx'_bounds.2]
  · -- d ≤ 1: min 1 p.2 ≤ 1
    exact min_le_left _ _
  · -- Ioo c d ⊆ U
    rw [hL]
    intro y hy
    simp only [Set.mem_iUnion, mem_sep_iff]
    refine ⟨p, hpL, ?_⟩
    rw [Set.mem_Ioo] at hy
    rw [Set.mem_Ico]
    rw [hc_def, hd_def] at hy
    rw [max_lt_iff] at hy
    rw [lt_min_iff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    constructor <;> linarith [hx_bounds.1, hx_bounds.2, hx'_bounds.1, hx'_bounds.2]

/-! ## Reducing a finite conjunction of congruences to one class -/

/-- The lcm of the moduli appearing in a list of congruences. -/
def congModulus (congs : List (ℕ × ℕ)) : ℕ :=
  (congs.map Prod.fst).foldr Nat.lcm 1

/-- If `a` satisfies every congruence in `congs`, then the set of common
solutions is exactly the residue class of `a` modulo the lcm of the moduli. -/
theorem nat_multiCong_eq_class (congs : List (ℕ × ℕ)) (a : ℕ)
    (ha : ∀ p ∈ congs, a ≡ p.2 [MOD p.1]) :
    {n : ℕ | ∀ p ∈ congs, n ≡ p.2 [MOD p.1]}
      = {n : ℕ | n ≡ a [MOD congModulus congs]} := by
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hn
    -- First show n ≡ a [MOD m] for each modulus m in congs
    have hna_all : ∀ p ∈ congs, n ≡ a [MOD p.1] := by
      intro p hp
      exact (hn p hp).trans (ha p hp).symm
    -- Now use induction to show n ≡ a [MOD lcm]
    unfold congModulus
    have hdvd_lcm : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ∣ xs.foldr Nat.lcm 1 := by
      intro xs x hx
      induction xs generalizing x with
      | nil => simp at hx
      | cons hd tl ih =>
        rcases List.mem_cons.mp hx with h | h
        · subst h; simp [List.foldr]; exact Nat.dvd_lcm_left _ _
        · simp [List.foldr]; exact Nat.dvd_trans (ih x h) (Nat.dvd_lcm_right _ _)
    unfold Nat.ModEq at *
    -- Goal: n % lcm = a % lcm
    -- We have: for all m in moduli, n % m = a % m
    -- Prove by induction on the list of moduli
    let moduli := congs.map Prod.fst
    have h_moduli : ∀ m ∈ moduli, n % m = a % m := by
      intro m hm
      simp only [moduli] at hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hna_all p hp
    -- Key lemma: if n ≡ a (mod m) and n ≡ a (mod k), then n ≡ a (mod lcm(m,k))
    have lcm_modEq : ∀ m k n a, n % m = a % m → n % k = a % k → n % Nat.lcm m k = a % Nat.lcm m k := by
      intro m k n a hnm hak
      -- Convert to integers: m ∣ (n - a) and k ∣ (n - a)
      have hn_int : (m : ℤ) ∣ (n : ℤ) - (a : ℤ) := by
        by_cases hm : m = 0
        · simp [hm] at hnm ⊢; omega
        · have h1 : (n : ℤ) % m = (n % m : ℕ) := by simp
          have h2 : (a : ℤ) % m = (a % m : ℕ) := by simp
          have h3 : (n : ℤ) / m = (n / m : ℕ) := by simp
          have h4 : (a : ℤ) / m = (a / m : ℕ) := by simp
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h1, h2, hnm]
          simp
      have hk_int : (k : ℤ) ∣ (n : ℤ) - (a : ℤ) := by
        by_cases hk : k = 0
        · simp [hk] at hak ⊢; omega
        · have h1 : (n : ℤ) % k = (n % k : ℕ) := by simp
          have h2 : (a : ℤ) % k = (a % k : ℕ) := by simp
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h1, h2, hak]
          simp
      have hlcm_int : (Nat.lcm m k : ℤ) ∣ (n : ℤ) - (a : ℤ) := by
        have hn_abs : (m : ℤ) ∣ Int.natAbs ((n : ℤ) - (a : ℤ)) := by simpa using hn_int
        have hk_abs : (k : ℤ) ∣ Int.natAbs ((n : ℤ) - (a : ℤ)) := by simpa using hk_int
        have hlcm_dvd : Int.lcm (m : ℤ) k ∣ Int.natAbs ((n : ℤ) - (a : ℤ)) := Int.lcm_dvd hn_abs hk_abs
        simpa [Int.natCast_dvd] using hlcm_dvd
      by_cases hlcm : Nat.lcm m k = 0
      · simp [hlcm] at hlcm_int ⊢; omega
      · have hlcm_pos : 0 < Nat.lcm m k := Nat.pos_of_ne_zero hlcm
        exact Nat.modEq_of_dvd (by simpa [Int.ofNat_sub] using hlcm_int.neg_right)
    -- Now prove by induction on the list
    have foldr_modEq : ∀ (xs : List ℕ), (∀ m ∈ xs, n % m = a % m) → n % xs.foldr Nat.lcm 1 = a % xs.foldr Nat.lcm 1 := by
      intro xs
      induction xs with
      | nil => simp [Nat.mod_one]
      | cons hd tl ih =>
        intro hxs
        have h_hd : n % hd = a % hd := hxs hd (by simp)
        have h_tl : ∀ m ∈ tl, n % m = a % m := fun m hm => hxs m (by simp [hm])
        have ih' := ih h_tl
        rw [List.foldr]
        exact lcm_modEq hd (tl.foldr Nat.lcm 1) n a h_hd ih'
    exact foldr_modEq moduli h_moduli
  · intro hn p hp
    have hdvd : p.1 ∣ congModulus congs := by
      unfold congModulus
      have hdvd_lcm : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ∣ xs.foldr Nat.lcm 1 := by
        intro xs x hx
        induction xs generalizing x with
        | nil => simp at hx
        | cons hd tl ih =>
          rcases List.mem_cons.mp hx with h | h
          · subst h; simp [List.foldr]; exact Nat.dvd_lcm_left _ _
          · simp [List.foldr]; exact Nat.dvd_trans (ih x h) (Nat.dvd_lcm_right _ _)
      exact hdvd_lcm _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hna : n ≡ a [MOD p.1] := Nat.ModEq.of_dvd hdvd hn
    have haj : a ≡ p.2 [MOD p.1] := ha p hp
    exact hna.trans haj

/-! ## Bounded gaps beat squares -/

/-- No perfect square lies strictly between two consecutive squares. -/
theorem not_isSquare_of_between {q n : ℕ} (h1 : q ^ 2 < n) (h2 : n < (q + 1) ^ 2) :
    ¬ ∃ r, n = r ^ 2 := by
  rintro ⟨r, rfl⟩
  have hqr : q < r := by
    by_contra hle
    push_neg at hle
    have : r ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    linarith
  have hrq : r < q + 1 := by
    by_contra hge
    push_neg at hge
    have : (q + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hge 2
    linarith
  linarith

/-- **Bounded gaps beat squares.** If a set `A ⊆ ℕ` has bounded gaps (every
window of length `G` contains a member), then it contains infinitely many
non-squares: for `q` large the gap `(q², (q+1)²)` has length `> G+1`, so it
contains a full length-`G` window, whose `A`-member is squeezed strictly between
consecutive squares and is therefore not a square. -/
theorem boundedGaps_nonsquares_infinite (A : Set ℕ) (G : ℕ)
    (h : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k ≤ m + G ∧ k ∈ A) :
    {n : ℕ | n ∈ A ∧ ¬ ∃ q, n = q ^ 2}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  -- Pick q large enough: q² > N and 2q > G
  let q := max (N + 1) (G + 1)
  have hq1 : q ^ 2 > N := by
    calc q ^ 2 ≥ (N + 1) ^ 2 := by
           apply Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
         _ > N := by nlinarith
  have hq2 : 2 * q > G := by
    calc 2 * q ≥ 2 * (G + 1) := by
           apply Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
         _ > G := by nlinarith
  -- The interval (q², (q+1)²) has length > G
  have hwindow : q ^ 2 + 1 + G < (q + 1) ^ 2 := by nlinarith
  -- Apply hypothesis h at m = q² + 1
  obtain ⟨k, hk1, hk2, hkA⟩ := h (q ^ 2 + 1)
  -- k > N
  have hkb : N < k := by omega
  -- k < (q+1)²
  have hku : k < (q + 1) ^ 2 := by omega
  -- k > q²
  have hkl : q ^ 2 < k := by omega
  -- k is not a square
  have hknss : ¬∃ r, k = r ^ 2 := not_isSquare_of_between hkl hku
  exact ⟨k, ⟨hkA, hknss⟩, hkb⟩

end QPCF.Gamma.Density
