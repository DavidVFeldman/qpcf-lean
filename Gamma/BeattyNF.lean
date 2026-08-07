import Gamma.Density
import Gamma.Structure

/-! # γ₅ support: the Beatty normal form (finite unions of cells)

A **cell** is a finite conjunction of congruences together with a finite
half-open interval union `U` read through `n ↦ {n·√2}`:
`cellSet (congs, U) = {n | (∀ (D,r) ∈ congs, n ≡ r [MOD D]) ∧ {n√2} ∈ U}`.

`HasNF S` records that `S` agrees, off a finite set, with a finite union of
cells whose interval data are finite Ico-unions. Cells are closed under
intersection (concatenate congruences, intersect `U`) and the complement of a
single cell is a finite union of cells, so finite unions of cells form a Boolean
algebra (up to finite sets). The Sturmian generators and the eventually periodic
sets are cells (resp. finite unions of cells), so every `BeattyCarrier` set
`HasNF`. -/

namespace QPCF.Gamma

open QPCF.Gamma.Density Set
set_option autoImplicit false

/-- A cell datum: a finite list of congruences `(D, r)` and an interval set. -/
abbrev Cell : Type := List (ℕ × ℕ) × Set ℝ

/-- The congruence conjunction of a cell. -/
def cellCong (congs : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ p ∈ congs, n ≡ p.2 [MOD p.1]

/-- The subset of `ℕ` cut out by a cell. -/
def cellSet (c : Cell) : Set ℕ :=
  {n | cellCong c.1 n ∧ Int.fract ((n : ℝ) * Real.sqrt 2) ∈ c.2}

/-- The union of a finite list of cells. -/
def cellsUnion (cells : List Cell) : Set ℕ :=
  ⋃ c ∈ cells, cellSet c

/-- `S` has a Beatty normal form: off a finite set it is a finite union of cells
with finite-Ico-union interval data. -/
def HasNF (S : Set ℕ) : Prop :=
  ∃ (cells : List Cell) (F : Finset ℕ),
    (∀ c ∈ cells, IsFiniteIcoUnion c.2) ∧
    (∀ n, n ∉ F → (n ∈ S ↔ n ∈ cellsUnion cells))

@[simp] theorem mem_cellsUnion {cells : List Cell} {n : ℕ} :
    n ∈ cellsUnion cells ↔ ∃ c ∈ cells, n ∈ cellSet c := by
  simp [cellsUnion]

/-- Combining two cells: concatenate congruences, intersect intervals. Its set is
the intersection of the two cell sets. -/
theorem cellSet_combine (c₁ c₂ : Cell) :
    cellSet (c₁.1 ++ c₂.1, c₁.2 ∩ c₂.2) = cellSet c₁ ∩ cellSet c₂ := by
  ext n
  simp [cellSet, cellCong, Set.mem_inter_iff]
  simp only [or_imp]
  simp only [and_imp, forall_and]
  tauto

/-- Intersection of two finite cell-unions is a finite cell-union. -/
theorem cells_inter (cs ds : List Cell)
    (hcs : ∀ c ∈ cs, IsFiniteIcoUnion c.2) (hds : ∀ c ∈ ds, IsFiniteIcoUnion c.2) :
    ∃ ps : List Cell, (∀ c ∈ ps, IsFiniteIcoUnion c.2) ∧
      cellsUnion cs ∩ cellsUnion ds = cellsUnion ps := by
  -- Define the list of combined cells
  let ps := ds.flatMap (fun d => cs.map (fun c => (c.1 ++ d.1, c.2 ∩ d.2)))
  use ps
  constructor
  · -- Prove all cells in ps have IsFiniteIcoUnion property
    intro c hc
    simp only [ps] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨d, hd, hd'⟩ := hc
    rw [List.mem_map] at hd'
    obtain ⟨e, he, rfl⟩ := hd'
    exact isFiniteIcoUnion_inter (hcs e he) (hds d hd)
  · -- Prove the equality of sets
    simp only [cellsUnion]
    ext n
    simp_rw [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨c, hc, hnc⟩, ⟨d, hd, hnd⟩⟩
      refine ⟨(c.1 ++ d.1, c.2 ∩ d.2), ?_, (cellSet_combine c d).symm ▸ ⟨hnc, hnd⟩⟩
      show (c.1 ++ d.1, c.2 ∩ d.2) ∈ ds.flatMap (fun d => cs.map (fun c => (c.1 ++ d.1, c.2 ∩ d.2)))
      simp_rw [List.mem_flatMap, List.mem_map]
      exact ⟨d, hd, c, hc, rfl⟩
    · rintro ⟨e, he, hne⟩
      rw [List.mem_flatMap] at he
      obtain ⟨d, hd, hd'⟩ := he
      simp_rw [List.mem_map] at hd'
      obtain ⟨c, hc, hc'⟩ := hd'
      rw [← hc'] at hne
      rw [cellSet_combine c d] at hne
      exact ⟨⟨c, hc, hne.1⟩, ⟨d, hd, hne.2⟩⟩

/-- `{n | {n√2} ∉ U}` is a single cell (congruence-free, interval `V` = complement
of `U` on the circle). -/
theorem fract_notMem_as_cell (U : Set ℝ) (hU : IsFiniteIcoUnion U) :
    ∃ d : Cell, IsFiniteIcoUnion d.2 ∧
      {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∉ U} = cellSet d := by
  obtain ⟨V, hV, hVU⟩ := isFiniteIcoUnion_compl01 hU
  refine ⟨(([] : List (ℕ × ℕ)), V), hV, ?_⟩
  ext n
  simp only [cellSet, cellCong, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
    Set.mem_setOf_eq, true_and]
  have hb : Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact (hVU _ hb).symm

/-- The complement of a single congruence is, off a finite set, a finite union of
cells (over the other residues; for modulus `0` it is everything but one point). -/
theorem cong_compl_cells (p : ℕ × ℕ) :
    ∃ (ds : List Cell) (F : Finset ℕ), (∀ d ∈ ds, IsFiniteIcoUnion d.2) ∧
      ∀ n, n ∉ F → (¬ (n ≡ p.2 [MOD p.1]) ↔ n ∈ cellsUnion ds) := by
  obtain ⟨D, r⟩ := p
  -- A single-residue cell `([(D, s)], Ico 0 1)` cuts out exactly `{n | n ≡ s [MOD D]}`
  -- (the interval `Ico 0 1` always contains the fractional part).
  have hcellmem : ∀ (s n : ℕ),
      n ∈ cellSet (([(D, s)] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1) ↔ n ≡ s [MOD D] := by
    intro s n
    simp only [cellSet, cellCong, List.mem_singleton, forall_eq, Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩⟩
  rcases Nat.eq_zero_or_pos D with hD0 | hD
  · -- `D = 0`: congruence mod `0` is equality; the complement is `univ \ {r}`,
    -- the whole cell off the finite error `{r}`.
    subst hD0
    refine ⟨[(([] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1)], {r}, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_singleton] at hd; subst hd; exact isFiniteIcoUnion_Ico01
    · intro n hn
      simp only [Finset.mem_singleton] at hn
      rw [mem_cellsUnion]
      constructor
      · intro _
        exact ⟨(([] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1), List.mem_singleton.mpr rfl,
          ⟨by intro q hq; simp at hq, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩⟩
      · intro _ hmod
        exact hn (by simpa [Nat.ModEq, Nat.mod_zero] using hmod)
  · -- `D > 0`: the complement is EXACTLY the union of the other residue classes
    -- `s < D`, `s ≠ r % D`, each wrapped as a single-residue cell.  No finite error.
    refine ⟨((List.range D).filter (fun s => decide (s ≠ r % D))).map
        (fun s => (([(D, s)] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1)), ∅, ?_, ?_⟩
    · intro d hd
      rw [List.mem_map] at hd
      obtain ⟨s, _, rfl⟩ := hd
      exact isFiniteIcoUnion_Ico01
    · intro n _
      rw [mem_cellsUnion]
      constructor
      · intro h
        refine ⟨(([(D, n % D)] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1), ?_,
          (hcellmem _ n).mpr (Nat.mod_modEq n D).symm⟩
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine ⟨n % D, ⟨Nat.mod_lt n hD, ?_⟩, rfl⟩
        intro he; exact h he
      · rintro ⟨c, hc, hnc⟩
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hc
        obtain ⟨s, ⟨hsD, hsr⟩, rfl⟩ := hc
        have hns : n ≡ s [MOD D] := (hcellmem s n).mp hnc
        intro hnr
        apply hsr
        have hsrr : s % D = r % D := by rw [← hns]; exact hnr
        rwa [Nat.mod_eq_of_lt hsD] at hsrr

/-- The complement of a congruence conjunction is, off a finite set, a finite
union of cells. -/
theorem cellCong_compl_cells (congs : List (ℕ × ℕ)) :
    ∃ (ds : List Cell) (F : Finset ℕ), (∀ d ∈ ds, IsFiniteIcoUnion d.2) ∧
      ∀ n, n ∉ F → (¬ cellCong congs n ↔ n ∈ cellsUnion ds) := by
  induction congs with
  | nil =>
    refine ⟨[], ∅, by simp, ?_⟩
    intro n _
    simp [cellCong, cellsUnion]
  | cons p rest ih =>
    obtain ⟨dr, Fr, hdr, hdreq⟩ := ih
    obtain ⟨dp, Fp, hdp, hdpeq⟩ := cong_compl_cells p
    refine ⟨dp ++ dr, Fp ∪ Fr, ?_, ?_⟩
    · intro d hd; rw [List.mem_append] at hd
      rcases hd with h | h
      · exact hdp d h
      · exact hdr d h
    · intro n hn
      rw [Finset.mem_union] at hn
      have hnp : n ∉ Fp := fun h => hn (Or.inl h)
      have hnr : n ∉ Fr := fun h => hn (Or.inr h)
      have hcong : cellCong (p :: rest) n ↔ (n ≡ p.2 [MOD p.1]) ∧ cellCong rest n := by
        simp only [cellCong, List.mem_cons, forall_eq_or_imp]
      rw [hcong, not_and_or, hdpeq n hnp, hdreq n hnr]
      simp only [cellsUnion, mem_iUnion, List.mem_append]
      constructor
      · rintro (⟨d, hd, hnd⟩ | ⟨d, hd, hnd⟩)
        · exact ⟨d, Or.inl hd, hnd⟩
        · exact ⟨d, Or.inr hd, hnd⟩
      · rintro ⟨d, hd, hnd⟩
        rcases hd with h | h
        · exact Or.inl ⟨d, h, hnd⟩
        · exact Or.inr ⟨d, h, hnd⟩

/-- The complement of a single cell is, off a finite set, a finite union of cells. -/
theorem single_cell_compl (c : Cell) (hc : IsFiniteIcoUnion c.2) :
    ∃ (ds : List Cell) (F : Finset ℕ), (∀ d ∈ ds, IsFiniteIcoUnion d.2) ∧
      ∀ n, n ∉ F → (n ∈ (cellSet c)ᶜ ↔ n ∈ cellsUnion ds) := by
  obtain ⟨dcong, Fcong, hdcong, hdcongeq⟩ := cellCong_compl_cells c.1
  obtain ⟨dU, hdU, hdUeq⟩ := fract_notMem_as_cell c.2 hc
  refine ⟨dcong ++ [dU], Fcong, ?_, ?_⟩
  · intro d hd; rw [List.mem_append] at hd
    rcases hd with h | h
    · exact hdcong d h
    · simp only [List.mem_singleton] at h; subst h; exact hdU
  · intro n hn
    have hUmem : (Int.fract ((n : ℝ) * Real.sqrt 2) ∉ c.2) ↔ n ∈ cellSet dU :=
      Set.ext_iff.mp hdUeq n
    rw [Set.mem_compl_iff]
    simp only [cellSet, Set.mem_setOf_eq, not_and_or]
    rw [hdcongeq n hn, hUmem]
    simp only [cellsUnion, mem_iUnion, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨d, hd, hnd⟩ | h)
      · exact ⟨d, Or.inl hd, hnd⟩
      · exact ⟨dU, Or.inr rfl, h⟩
    · rintro ⟨d, hd, hnd⟩
      rcases hd with h | rfl
      · exact Or.inl ⟨d, h, hnd⟩
      · exact Or.inr hnd

/-- `cellsUnion` on a cons decomposes as a union. -/
theorem cellsUnion_cons (c : Cell) (cs : List Cell) :
    cellsUnion (c :: cs) = cellSet c ∪ cellsUnion cs := by
  ext n; simp only [cellsUnion, Set.mem_iUnion, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨d, (rfl | hd), hnd⟩
    · exact Or.inl hnd
    · exact Or.inr ⟨d, hd, hnd⟩
  · rintro (h | ⟨d, hd, hnd⟩)
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨d, Or.inr hd, hnd⟩

/-- `[0,1)` as the interval of an all-satisfied cell: its cell set is everything. -/
theorem cellSet_Ico01_univ : cellSet (([] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1) = Set.univ := by
  ext n
  simp only [cellSet, cellCong, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
    Set.mem_setOf_eq, Set.mem_univ, iff_true, true_and]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The complement of a finite cell-union is, off a finite set, a finite
cell-union. -/
theorem cells_compl (cs : List Cell) (hcs : ∀ c ∈ cs, IsFiniteIcoUnion c.2) :
    ∃ (ds : List Cell) (F : Finset ℕ), (∀ d ∈ ds, IsFiniteIcoUnion d.2) ∧
      ∀ n, n ∉ F → (n ∈ (cellsUnion cs)ᶜ ↔ n ∈ cellsUnion ds) := by
  induction cs with
  | nil =>
    refine ⟨[(([] : List (ℕ × ℕ)), Set.Ico (0:ℝ) 1)], ∅, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_singleton] at hd; subst hd; exact isFiniteIcoUnion_Ico01
    · intro n _
      rw [cellsUnion_cons, cellSet_Ico01_univ]
      simp [cellsUnion]
  | cons c rest ih =>
    obtain ⟨dr, Fr, hdr, hdreq⟩ := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    obtain ⟨dc, Fc, hdc, hdceq⟩ := single_cell_compl c (hcs c List.mem_cons_self)
    obtain ⟨ps, hps, hpseq⟩ := cells_inter dc dr hdc hdr
    refine ⟨ps, Fc ∪ Fr, hps, ?_⟩
    intro n hn
    rw [Finset.mem_union] at hn
    have hnc : n ∉ Fc := fun h => hn (Or.inl h)
    have hnr : n ∉ Fr := fun h => hn (Or.inr h)
    rw [cellsUnion_cons, Set.compl_union, Set.mem_inter_iff, hdceq n hnc, hdreq n hnr]
    have hx := Set.ext_iff.mp hpseq n
    rw [Set.mem_inter_iff] at hx
    exact hx

theorem hasNF_union {S T : Set ℕ} (hS : HasNF S) (hT : HasNF T) : HasNF (S ∪ T) := by
  obtain ⟨cells_S, F_S, hcells_S, hS_equiv⟩ := hS
  obtain ⟨cells_T, F_T, hcells_T, hT_equiv⟩ := hT
  use cells_S ++ cells_T, F_S ∪ F_T
  refine ⟨?_, ?_⟩
  · -- All cells have IsFiniteIcoUnion
    intro c hc
    rw [List.mem_append] at hc
    cases hc with
    | inl h => exact hcells_S c h
    | inr h => exact hcells_T c h
  · -- Equivalence for elements outside F_S ∪ F_T
    intro n hn
    simp only [Set.mem_union]
    rw [Finset.mem_union] at hn
    have hnS : n ∉ F_S := fun h => hn (Or.inl h)
    have hnT : n ∉ F_T := fun h => hn (Or.inr h)
    rw [hS_equiv n hnS, hT_equiv n hnT]
    simp only [cellsUnion, mem_iUnion, List.mem_append]
    constructor
    · rintro (⟨i, hi, hni⟩ | ⟨i, hi, hni⟩)
      · exact ⟨i, Or.inl hi, hni⟩
      · exact ⟨i, Or.inr hi, hni⟩
    · rintro ⟨i, hi, hni⟩; cases hi with
      | inl h => left; exact ⟨i, h, hni⟩
      | inr h => right; exact ⟨i, h, hni⟩

theorem hasNF_inter {S T : Set ℕ} (hS : HasNF S) (hT : HasNF T) : HasNF (S ∩ T) := by
  obtain ⟨cS, FS, hcS, hSeq⟩ := hS
  obtain ⟨cT, FT, hcT, hTeq⟩ := hT
  obtain ⟨ps, hps, hpseq⟩ := cells_inter cS cT hcS hcT
  refine ⟨ps, FS ∪ FT, hps, ?_⟩
  intro n hn
  rw [Finset.mem_union] at hn
  have hnS : n ∉ FS := fun h => hn (Or.inl h)
  have hnT : n ∉ FT := fun h => hn (Or.inr h)
  rw [Set.mem_inter_iff, hSeq n hnS, hTeq n hnT]
  have hx := Set.ext_iff.mp hpseq n
  rw [Set.mem_inter_iff] at hx
  exact hx

theorem hasNF_compl {S : Set ℕ} (hS : HasNF S) : HasNF Sᶜ := by
  obtain ⟨cs, F, hcs, hSeq⟩ := hS
  obtain ⟨ds, F', hds, hdseq⟩ := cells_compl cs hcs
  refine ⟨ds, F ∪ F', hds, ?_⟩
  intro n hn
  rw [Finset.mem_union] at hn
  have hnF : n ∉ F := fun h => hn (Or.inl h)
  have hnF' : n ∉ F' := fun h => hn (Or.inr h)
  rw [Set.mem_compl_iff, hSeq n hnF]
  have hx := hdseq n hnF'
  rw [Set.mem_compl_iff] at hx
  exact hx

/-- A Sturmian generator is a single cell (no congruence, interval `[a,b)`). -/
theorem hasNF_sturmian (a b : ℚ) :
    HasNF {n : ℕ | Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico (a : ℝ) (b : ℝ)} := by
  -- Use a single cell with no congruences and interval Set.Ico a b
  refine ⟨[(∅, Set.Ico (a : ℝ) (b : ℝ))], ∅, ?_, ?_⟩
  · -- All cells have IsFiniteIcoUnion interval data
    simp
    exact ⟨[((a : ℝ), (b : ℝ))], by simp⟩
  · -- Off the empty set, the set equals cellsUnion
    simp [cellsUnion, cellSet, cellCong]

/-- An eventually periodic set is, off a finite prefix, a finite union of
residue-class cells (interval data `[0,1)`, always satisfied). -/
theorem hasNF_ep {S : Set ℕ} (h : EventuallyPeriodic S) : HasNF S := by
  obtain ⟨χ, hS, N, p, hp, hperiod⟩ := h
  -- For each residue class r mod p, determine if it's eventually in S
  -- by checking if the first element ≥ N in that class has χ = true
  let residueInS : ℕ → Bool := fun r => χ (N + (r + p - N % p) % p)
  -- The list of residues that are eventually in S
  let residues : List ℕ := List.range p |>.filter (fun r => residueInS r = true)
  -- Each cell has congruence (p, r) and interval [0, 1)
  let cells : List Cell := residues.map (fun r => ([(p, r)], Set.Ico 0 1))
  use cells
  use Finset.range N
  constructor
  · -- All cells have IsFiniteIcoUnion interval data
    intro c hc
    simp [cells] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact isFiniteIcoUnion_Ico01
  · -- For n ∉ F, n ∈ S ↔ n ∈ cellsUnion cells
    intro n hn
    simp [Finset.mem_range] at hn
    rw [hS]
    simp only [Set.mem_setOf_eq]
    -- n ≥ N, so by periodicity χ(n) = χ(N + (n - N) % p)
    have hχ_eq : χ n = χ (N + (n - N) % p) := by
      have hex : n = N + (n - N) % p + p * ((n - N) / p) := by
        have := Nat.div_add_mod (n - N) p
        omega
      have help : ∀ k, χ (N + (n - N) % p + p * k) = χ (N + (n - N) % p) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hge : N ≤ N + (n - N) % p + p * k := by nlinarith [Nat.zero_le ((n - N) % p), Nat.zero_le k]
          rw [show N + (n - N) % p + p * (k + 1) = (N + (n - N) % p + p * k) + p by ring, hperiod _ hge]
          exact ih
      conv_lhs => rw [hex, help]
    -- Key relation: n % p = (N + (n - N) % p) % p
    have hmod : n % p = (N + (n - N) % p) % p := by
      conv_lhs => rw [show n = N + (n - N) by omega]
      rw [Nat.add_mod]
      simp [Nat.mod_mod]
    -- For n ≥ N, χ(n) = true iff n % p ∈ residues
    rw [hχ_eq]
    -- n ∈ cellsUnion cells ↔ n % p ∈ residues
    -- Because: n ∈ cellSet (([(p, r)]), [0,1)) ↔ n ≡ r [MOD p] ∧ fract ∈ [0,1)
    -- The fract condition is always true, so n ∈ cellsUnion ↔ ∃ r ∈ residues, n ≡ r [MOD p]
    --              ↔ n % p ∈ residues
    -- Step 1: n ∈ cellsUnion cells ↔ n % p ∈ residues
    have hcells : n ∈ cellsUnion cells ↔ n % p ∈ residues := by
      rw [mem_cellsUnion]
      -- cells = List.map (fun r => ([(p, r)], Ico 0 1)) residues
      -- n ∈ cellSet (([(p, r)]), [0,1)) ↔ n ≡ r [MOD p] (fract condition is always true)
      simp only [cells, List.mem_map]
      constructor
      · -- Forward: ∃ c ∈ cells, n ∈ cellSet c → n % p ∈ residues
        intro ⟨c, hc, hnc⟩
        obtain ⟨r, hr, rfl⟩ := hc
        -- c = (([(p, r)]), Ico 0 1)
        rw [cellSet] at hnc
        obtain ⟨hcong, _⟩ := hnc
        -- hcong : cellCong [(p, r)] n means n ≡ r [MOD p]
        simp [cellCong] at hcong
        -- hcong : n ≡ r [MOD p], i.e., n % p = r % p
        rw [Nat.ModEq] at hcong
        -- Since r < p (as r ∈ residues ⊆ List.range p), r % p = r
        have hr_lt : r < p := by
          have := List.mem_filter.mp hr
          exact List.mem_range.mp this.1
        rw [Nat.mod_eq_of_lt hr_lt] at hcong
        exact hcong ▸ hr
      · -- Backward: n % p ∈ residues → ∃ c ∈ cells, n ∈ cellSet c
        intro hn_res
        use (([(p, n % p)]), Set.Ico 0 1)
        constructor
        · exact ⟨n % p, hn_res, rfl⟩
        · rw [cellSet]
          constructor
          · simp [cellCong]
            exact (Nat.mod_modEq n p).symm
          · -- Int.fract (n * √2) ∈ [0, 1) is always true
            exact Set.mem_Ico.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [hcells]
    -- Key: N + (n - N) % p = N + ((n % p) + p - N % p) % p
    -- Both are in [N, N+p) and congruent to n % p (mod p), so they're equal
    have hkey : N + (n - N) % p = N + ((n % p) + p - N % p) % p := by
      congr 1
      -- Goal: (n - N) % p = (n % p + p - N % p) % p
      have hr : n % p < p := Nat.mod_lt _ hp
      have hb : N % p < p := Nat.mod_lt _ hp
      have hnN : n - N = p * (n / p) + n % p - (p * (N / p) + N % p) := by
        rw [Nat.div_add_mod n p, Nat.div_add_mod N p]
      -- Key modular arithmetic fact: n - N ≡ n % p - N % p (mod p)
      -- And n % p + p - N % p ≡ n % p - N % p (mod p)
      -- So both sides are congruent mod p, hence equal mod p
      have h1 : (n - N) % p = (n % p + p - N % p) % p := by
        rw [hmod]
        set r := (n - N) % p with hr_def
        have hr_lt : r < p := Nat.mod_lt _ hp
        rw [Nat.add_mod]
        simp only [Nat.mod_eq_of_lt hr_lt]
        by_cases h : N % p + r < p
        · -- Case N % p + r < p
          rw [Nat.mod_eq_of_lt h]
          have : N % p + r + p - N % p = r + p := by omega
          rw [this, Nat.add_mod]
          simp [Nat.mod_eq_of_lt hr_lt]
        · -- Case N % p + r ≥ p
          have h2 : N % p + r < 2 * p := by omega
          have h3 : N % p + r - p < p := by omega
          have hle : p ≤ N % p + r := by omega
          have h4 : (N % p + r) % p = (N % p + r - p) % p := Nat.mod_eq_sub_mod hle
          have h5 : (N % p + r - p) % p = N % p + r - p := Nat.mod_eq_of_lt h3
          rw [h4, h5]
          have heq : N % p + r - p + p - N % p = r := by omega
          rw [heq, Nat.mod_eq_of_lt hr_lt]
      exact h1
    rw [hkey]
    -- Now: χ (N + ((n % p) + p - N % p) % p) = true ↔ n % p ∈ residues
    -- By definition of residues, n % p ∈ residues ↔ residueInS (n % p) = true
    -- residueInS (n % p) = χ (N + ((n % p) + p - N % p) % p)
    have hr : n % p < p := Nat.mod_lt _ hp
    simp only [residues, List.mem_filter, List.mem_range, residueInS]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨hr, h⟩
    · intro ⟨hr', hχ⟩
      exact hχ

/-- Structure of an infinite cell: it has a congruence solution `a`, and its
interval data contains a nondegenerate open subinterval of `[0,1]`. -/
theorem cellSet_infinite_structure (c : Cell) (hc : IsFiniteIcoUnion c.2)
    (hinf : (cellSet c).Infinite) :
    ∃ (a : ℕ) (cc dd : ℝ),
      cellCong c.1 a ∧ 0 ≤ cc ∧ cc < dd ∧ dd ≤ 1 ∧ Set.Ioo cc dd ⊆ c.2 := by
  -- First, get an element from cellSet c (it's nonempty since infinite)
  have hne : (cellSet c).Nonempty := hinf.nonempty
  obtain ⟨n, hn⟩ := hne
  -- n satisfies the congruences
  have hcong : cellCong c.1 n := hn.1
  -- The fractional part {n * √2} is in c.2 and lies in [0, 1)
  have hfrac_mem : Int.fract ((n : ℝ) * Real.sqrt 2) ∈ c.2 := hn.2
  have hfrac_bounds : Int.fract ((n : ℝ) * Real.sqrt 2) ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- Need n > 0 to ensure frac > 0 (since √2 is irrational)
  -- Since cellSet is infinite, there exists some m > 0 in cellSet c
  have h_inf : (cellSet c).Infinite := hinf
  have : ∃ m ∈ cellSet c, m > 0 := by
    by_contra hall
    push_neg at hall
    have hsub : cellSet c ⊆ {0} := by
      intro m hm
      exact Nat.eq_zero_of_le_zero (hall m hm)
    have : (cellSet c).Finite := Set.Finite.subset (Set.finite_singleton 0) hsub
    exact h_inf this
  obtain ⟨m, hm, hm_pos⟩ := this
  -- Use m to ensure the fractional part is in (0, 1)
  have hcong_m : cellCong c.1 m := hm.1
  have hfrac_mem_m : Int.fract ((m : ℝ) * Real.sqrt 2) ∈ c.2 := hm.2
  have hfrac_upper : Int.fract ((m : ℝ) * Real.sqrt 2) < 1 := Int.fract_lt_one _
  have hfrac_pos : Int.fract ((m : ℝ) * Real.sqrt 2) > 0 := by
    by_contra h
    push_neg at h
    have hzero : Int.fract ((m : ℝ) * Real.sqrt 2) = 0 := le_antisymm h (Int.fract_nonneg _)
    rw [Int.fract_eq_iff] at hzero
    obtain ⟨k, hk⟩ := hzero.2.2
    -- If m * √2 ∈ ℤ, then √2 is rational, contradiction
    have hrat : ∃ q : ℚ, Real.sqrt 2 = q := by
      use k / m
      rw [show (↑k / ↑m : ℚ) = (k : ℝ) / m by simp]
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hm_pos.ne')]
      rw [sub_zero] at hk
      linarith [hk]
    exact irrational_sqrt_two ⟨hrat.choose, hrat.choose_spec.symm⟩
  -- c.2 ∩ Ioo 0 1 is nonempty
  have hne_Ioo : (c.2 ∩ Set.Ioo (0 : ℝ) 1).Nonempty := ⟨Int.fract ((m : ℝ) * Real.sqrt 2), hfrac_mem_m, ⟨hfrac_pos, hfrac_upper⟩⟩
  -- Use isFiniteIcoUnion_contains_Ioo
  obtain ⟨cc, dd, hcc, hcd, hdd, hsub⟩ := isFiniteIcoUnion_contains_Ioo hc hne_Ioo
  refine ⟨m, cc, dd, hcong_m, hcc, hcd, hdd, hsub⟩

end QPCF.Gamma
