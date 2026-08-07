import RequestProject.QPCF.PQStructure

/-!
# All-residues, single-modulus quasi-polynomiality of governed partial quotients

This file upgrades the *class-restricted* forward result of `PQStructure.lean`
(`realPQ_floor_quasiPoly_on_class`: agrees with a quasi-polynomial along **one** adapted
residue class) to the **all-residues, single-modulus** statement:

> For `a` governed by a single **irrational** `L` (this covers every flagship example of
> the paper — `R_N`, `cos(1/n)`, `((n+1)/n)^α`), the depth-`m` integer partial-quotient
> function `n ↦ ⌊realPQ m (a n)⌋` is **eventually equal to a genuine quasi-polynomial**
> (one modulus, all residues) at each fixed depth `m`.

That is `realPQ_floor_isQuasiPoly_of_governs`, which lands exactly in Definition 3.2,
case (A), *for all residues at once*.

## The construction (finite frontier at fixed depth `m`)

The crux is that at a **fixed** depth `m` the branch tree has a *finite frontier*: only
finitely many depth-`m` tower values occur, all captured by residues modulo a single
modulus.  We build this frontier explicitly with a **global refining modulus schedule**
`allResModulus` and the associated depth-`k` tower family `allResTower`:

* `allResModulus L 0 = chosenPeriod L`, a floor period of `L`;
* `allResModulus L (k+1)` is `allResModulus L k` times the product, over all residues
  `r` modulo `allResModulus L k`, of a floor period of the next tower value
  `bgauss (allResTower L k r) (allResModulus L k) r`.

Because `bgauss F D r` depends on `r` only through `r % D`, this single global schedule
is simultaneously a floor period of **every** depth-`k` tower value
(`allResTower_isFloorPeriod`), so each residue thread yields a genuine `BranchDatum`
(`allResBranch`).  Applying the verified `per_residue_stability` to the finitely many
residue threads modulo `allResModulus L m` and taking the (finite) maximum of the
per-class thresholds gives the all-residues statement.

This is the **forward** direction only (governance ⟹ partial-quotient structure); it is
independent of, and must not be conflated with, the converse bridge obligations
(P4/P5 in `MainTheoremBridge.lean`).

All results in this file are `sorry`-free and use only the standard axioms.
-/

namespace QPCF

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

variable {L : ℚ⸨X⸩}

/-! ## A chosen floor period (any one works; non-canonical is fine here) -/

/-- A chosen floor period of `F` (via `isFloorPeriod_exists`). -/
noncomputable def chosenPeriod (F : ℚ⸨X⸩) : ℕ := (isFloorPeriod_exists F).choose

theorem chosenPeriod_spec (F : ℚ⸨X⸩) : IsFloorPeriod F (chosenPeriod F) :=
  (isFloorPeriod_exists F).choose_spec

theorem chosenPeriod_pos (F : ℚ⸨X⸩) : 0 < chosenPeriod F := (chosenPeriod_spec F).1

/-! ## The global refining modulus schedule and the depth-`k` tower family -/

/-- The frontier data at depth `k`: a modulus together with the depth-`k` tower value as
a function of the residue.  `allResTower L k r` depends on `r` only through `r %
allResModulus L k`. -/
noncomputable def allResData (L : ℚ⸨X⸩) : ℕ → ℕ × (ℕ → ℚ⸨X⸩)
  | 0 => (chosenPeriod L, fun _ => L)
  | (k+1) =>
      ((allResData L k).1 * ∏ r ∈ Finset.range (allResData L k).1,
          chosenPeriod (bgauss ((allResData L k).2 r) (allResData L k).1 r),
       fun r => bgauss ((allResData L k).2 (r % (allResData L k).1)) (allResData L k).1
          (r % (allResData L k).1))

/-- The global refining modulus schedule. -/
noncomputable def allResModulus (L : ℚ⸨X⸩) (k : ℕ) : ℕ := (allResData L k).1

/-- The depth-`k` tower value as a function of the residue. -/
noncomputable def allResTower (L : ℚ⸨X⸩) (k : ℕ) (r : ℕ) : ℚ⸨X⸩ := (allResData L k).2 r

@[simp] theorem allResModulus_zero : allResModulus L 0 = chosenPeriod L := rfl

@[simp] theorem allResTower_zero (r : ℕ) : allResTower L 0 r = L := rfl

theorem allResModulus_succ (k : ℕ) :
    allResModulus L (k + 1) = allResModulus L k *
      ∏ r ∈ Finset.range (allResModulus L k),
        chosenPeriod (bgauss (allResTower L k r) (allResModulus L k) r) := rfl

theorem allResTower_succ (k r : ℕ) :
    allResTower L (k + 1) r =
      bgauss (allResTower L k (r % allResModulus L k)) (allResModulus L k)
        (r % allResModulus L k) := rfl

/-- The global schedule is positive. -/
theorem allResModulus_pos (L : ℚ⸨X⸩) (k : ℕ) : 0 < allResModulus L k := by
  induction k with
  | zero => simpa using chosenPeriod_pos L
  | succ k ih =>
    rw [allResModulus_succ]
    exact Nat.mul_pos ih (Finset.prod_pos (fun r _ => chosenPeriod_pos _))

/-- The global schedule is refining. -/
theorem allResModulus_dvd_succ (L : ℚ⸨X⸩) (k : ℕ) :
    allResModulus L k ∣ allResModulus L (k + 1) := by
  rw [allResModulus_succ]; exact dvd_mul_right _ _

/-- **Key uniformity.**  The single global modulus `allResModulus L k` is a floor period
of **every** depth-`k` tower value simultaneously. -/
theorem allResTower_isFloorPeriod (L : ℚ⸨X⸩) (k r : ℕ) :
    IsFloorPeriod (allResTower L k r) (allResModulus L k) := by
  induction k with
  | zero => simpa using chosenPeriod_spec L
  | succ k ih =>
    rw [allResTower_succ]
    set s := r % allResModulus L k with hs
    have hslt : s < allResModulus L k := Nat.mod_lt _ (allResModulus_pos L k)
    have hdvd : chosenPeriod (bgauss (allResTower L k s) (allResModulus L k) s)
        ∣ allResModulus L (k + 1) := by
      rw [allResModulus_succ]
      exact (Finset.dvd_prod_of_mem
        (fun r => chosenPeriod (bgauss (allResTower L k r) (allResModulus L k) r))
        (Finset.mem_range.2 hslt)).mul_left (allResModulus L k)
    exact IsFloorPeriod.of_dvd (chosenPeriod_spec _) (allResModulus_pos L (k + 1)) hdvd

/-! ## Residue threads and the associated branch data -/

/-- The residue thread through a value `v`: its residues along the global schedule. -/
noncomputable def allResThread (L : ℚ⸨X⸩) (v : ℕ) (k : ℕ) : ℕ := v % allResModulus L k

theorem allResThread_coh (L : ℚ⸨X⸩) (v : ℕ) (k : ℕ) :
    allResThread L v (k + 1) ≡ allResThread L v k [MOD allResModulus L k] := by
  show (v % allResModulus L (k + 1)) % allResModulus L k
      = (v % allResModulus L k) % allResModulus L k
  rw [Nat.mod_mod_of_dvd v (allResModulus_dvd_succ L k), Nat.mod_mod]

/-- The branch tower along a residue thread matches the frontier tower family. -/
theorem btower_eq (L : ℚ⸨X⸩) (v k : ℕ) :
    btower L (allResModulus L) (allResThread L v) k
      = allResTower L k (v % allResModulus L k) := by
  induction k with
  | zero => simp [btower]
  | succ k ih =>
    rw [btower, ih, allResTower_succ]
    have h : (v % allResModulus L (k + 1)) % allResModulus L k = v % allResModulus L k :=
      Nat.mod_mod_of_dvd v (allResModulus_dvd_succ L k)
    rw [h]
    rfl

/-- The `BranchDatum` associated to the residue thread through `v`, built from the global
schedule. -/
noncomputable def allResBranch (L : ℚ⸨X⸩) (v : ℕ) : BranchDatum L where
  Ds := allResModulus L
  b := allResThread L v
  hDpos := allResModulus_pos L
  hdvd := allResModulus_dvd_succ L
  hcoh := allResThread_coh L v
  hper := fun k => by
    rw [btower_eq]; exact allResTower_isFloorPeriod L k _

@[simp] theorem allResBranch_Ds (L : ℚ⸨X⸩) (v : ℕ) :
    (allResBranch L v).Ds = allResModulus L := rfl

@[simp] theorem allResBranch_b (L : ℚ⸨X⸩) (v : ℕ) :
    (allResBranch L v).b = allResThread L v := rfl

theorem allResBranch_tower (L : ℚ⸨X⸩) (v m : ℕ) :
    (allResBranch L v).tower m = allResTower L m (v % allResModulus L m) :=
  btower_eq L v m

/-! ## A quasi-polynomial from a per-residue family of polynomials -/

/-
The floor of a per-residue family of rational polynomials is a quasi-polynomial.
-/
theorem floorFamily_isQuasiPoly {D : ℕ} (hD : 0 < D) (P : ZMod D → Polynomial ℚ) :
    IsQuasiPoly (fun n => ⌊(P (n : ZMod D)).eval (n : ℚ)⌋) := by
  -- By `fract_poly_periodic`, there exists a period `Er r` such that `Int.fract (P r).eval m = Int.fract (P r).eval n` whenever `m ≡ n [MOD Er r]`.
  obtain ⟨E, hE⟩ : ∃ E > 0, ∀ r : ZMod D, ∀ m n : ℕ, m ≡ n [MOD E] → Int.fract ((P r).eval (m : ℚ)) = Int.fract ((P r).eval (n : ℚ)) := by
    choose! E hE₁ hE₂ using fun r => QPCF.fract_poly_periodic ( P r );
    rcases D with ( _ | _ | D ) <;> simp_all +decide [ ZMod ];
    · exact ⟨ E 0, hE₁, hE₂ ⟩;
    · exact ⟨ ∏ r : Fin ( D + 1 + 1 ), E r, Finset.prod_pos fun _ _ => hE₁ _, fun r m n hmn => hE₂ r m n <| hmn.of_dvd <| Finset.dvd_prod_of_mem _ <| Finset.mem_univ _ ⟩;
  refine' ⟨ E * D, mul_pos hE.1 hD, fun z => ( P ( z.val : ZMod D ) ) - Polynomial.C ( Int.fract ( ( P ( z.val : ZMod D ) ).eval ( z.val : ℚ ) ) ), fun n => _ ⟩ ; simp +decide [ ZMod.val_natCast ];
  rw [ show ( n : ZMod D ) = ( n % ( E * D ) : ℕ ) from ?_ ];
  · have := hE.2 ( n % ( E * D ) ) n ( n % ( E * D ) ) ?_ <;> simp_all +decide [ Nat.ModEq ];
    rw [ ← this, Int.fract ] ; ring;
  · simp +decide [ ZMod.natCast_eq_natCast_iff' ]

/-! ## The all-residues upgrade -/

/-- **All-residues forward direction (Definition 3.2, case (A), single modulus).**
For `a` governed by an irrational Laurent series `L`, at each fixed continued-fraction
depth `m` the integer partial-quotient function `n ↦ ⌊realPQ m (a n)⌋` is eventually
equal to a genuine quasi-polynomial in `n` — one modulus covering **all** residues.

This strengthens `realPQ_floor_quasiPoly_on_class` (which covers only one adapted class)
to the full all-residues statement, via the finite depth-`m` frontier built above. It is
the honest, machine-checked forward half of the paper's identification of the sequence
space with the governance ring, delivered at all residues. -/
theorem realPQ_floor_isQuasiPoly_of_governs
    (hL : ¬ IsRat L) (a : ℕ → ℝ) (hgov : Governs L a) (m : ℕ) :
    ∃ g : ℕ → ℤ, IsQuasiPoly g ∧
      (∀ᶠ n : ℕ in atTop, ⌊realPQ m (a n)⌋ = g n) := by
  set D := allResModulus L m with hDdef
  have hDpos : 0 < D := allResModulus_pos L m
  haveI : NeZero D := ⟨hDpos.ne'⟩
  refine ⟨fun n =>
      ⌊(bfloorPoly (allResTower L m ((n : ZMod D).val)) D ((n : ZMod D).val)).eval (n : ℚ)⌋,
    floorFamily_isQuasiPoly hDpos
      (fun r => bfloorPoly (allResTower L m r.val) D r.val), ?_⟩
  -- The finitely many per-class stability statements.
  have key : ∀ r ∈ Finset.range D, ∀ᶠ n : ℕ in atTop,
      n ≡ r [MOD D] →
        realPQ m (a n) = ((bfloorVal (allResTower L m r) D r n : ℚ) : ℝ) := by
    intro r hr
    have hrlt : r < D := Finset.mem_range.1 hr
    have hstab := (allResBranch L r).per_residue_stability hL a hgov m m le_rfl
    rw [allResBranch_Ds, allResBranch_b, allResBranch_tower] at hstab
    simp only [allResThread] at hstab
    rw [← hDdef] at hstab
    rw [Nat.mod_eq_of_lt hrlt] at hstab
    exact hstab
  have hall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Finset.range D,
      n ≡ r [MOD D] →
        realPQ m (a n) = ((bfloorVal (allResTower L m r) D r n : ℚ) : ℝ) :=
    (Finset.eventually_all (Finset.range D)).2 key
  filter_upwards [hall, eventually_ge_atTop 1] with n hn hn1
  have hr : n % D ∈ Finset.range D := Finset.mem_range.2 (Nat.mod_lt _ hDpos)
  have hmod : n ≡ n % D [MOD D] := (Nat.mod_modEq n D).symm
  have heq := hn (n % D) hr hmod
  have hval : ((n : ZMod D).val) = n % D := by rw [ZMod.val_natCast]
  rw [heq, Rat.floor_cast, hval, ← bfloorVal_eq_bfloorPoly_eval]
end QPCF
