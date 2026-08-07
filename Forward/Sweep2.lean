import Forward.Sweep
import Forward.Rigidity

/-!
# Verification sweep, part 2

The corrected floor is keyed by the polynomial part of the Laurent value.  Unlike the
old `threadBranch` definition, this makes the chosen period stable whenever the
Laurent values agree below exponent `1`.
-/

namespace QPCF

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter Topology HahnSeries
open scoped LaurentSeries BigOperators

/-! ## Group A: the canonical corrected depth-zero floor family -/

/-- The Laurent-polynomial part on which floor periodicity actually depends. -/
noncomputable def bfloorCore (L : ℚ⸨X⸩) : ℚ⸨X⸩ := HahnSeries.truncLT (1 : ℤ) L

/-- A canonical period: the existing choice is applied only to the polynomial part.
Thus equal polynomial parts give definitionally equal selected periods. -/
noncomputable def canonicalFloorPeriod (L : ℚ⸨X⸩) : ℕ :=
  chosenPeriod (bfloorCore L)

/-- The residue of a thread modulo the canonical floor period. -/
noncomputable def canonicalFloorResidue (L : ℚ⸨X⸩) (t : ZHat) : ℕ :=
  (ZHat.proj (canonicalFloorPeriod L) t).val % canonicalFloorPeriod L

/-- The canonical corrected branch floor at `t`. -/
noncomputable def bfloorFamilyValue (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) : ℚ⸨X⸩ :=
  let L := F t
  boffset L (canonicalFloorPeriod L) (canonicalFloorResidue L t)

/-- Pointwise corrected fractional value. -/
noncomputable def fractFamilyValue (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) : ℚ⸨X⸩ :=
  F t - bfloorFamilyValue F t

/-
Algebraic stability of the canonical floor datum: equality below exponent one,
stability of the first nonzero positive-tail coefficient, and equality of the relevant
thread residue force equality of the corrected Laurent-polynomial floor.
-/
lemma bfloorFamilyValue_eq_of_stable
    (F : C(ZHat, ℚ⸨X⸩)) (t y : ZHat)
    (hcore : bfloorCore (F y) = bfloorCore (F t))
    (htail :
      (F y - HahnSeries.truncLT (1 : ℤ) (F y)).leadingCoeff =
        (F t - HahnSeries.truncLT (1 : ℤ) (F t)).leadingCoeff)
    (hproj : ZHat.proj (canonicalFloorPeriod (F t)) y =
      ZHat.proj (canonicalFloorPeriod (F t)) t) :
    bfloorFamilyValue F y = bfloorFamilyValue F t := by
  -- By combining the identities above, we get the desired bfloor equality.
  simp [bfloorFamilyValue, boffset, bcorr, bconst, bfloorCore, hcore, hproj];
  unfold canonicalFloorResidue at *; simp_all +decide [ bfloorCore ] ;
  unfold pvalQ; simp_all +decide [ Int.floor_eq_iff ] ;
  have h_coeff_eq : ∀ k ≤ 0, (F y).coeff k = (F t).coeff k := by
    intro k hk; replace hcore := congr_arg ( fun f => f.coeff k ) hcore; simp_all +decide [ HahnSeries.coeff_truncLT ] ;
    lia;
  rw [ show canonicalFloorPeriod ( F y ) = canonicalFloorPeriod ( F t ) from ?_ ];
  · grind;
  · unfold canonicalFloorPeriod; simp_all +decide [ bfloorCore ] ;

/-! The continuous bundling is stated in `Forward.Sweep3`, where the required
pointwise-nonzero hypothesis is available. -/

/-! ## Group C: the floor-instability witness -/

/-- The sequence `1 - exp (-n)`. -/
noncomputable def oneSubExpSeq (n : ℕ) : ℝ := 1 - Real.exp (-(n : ℝ))

/-
The first three complete-quotient computations for `1-exp(-n)`, including
super-polynomial growth of the third partial quotient.
-/
theorem proposition_C_one_sub_exp :
    (∀ n : ℕ, 1 ≤ n → realPQ 0 (oneSubExpSeq n) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → realPQ 1 (oneSubExpSeq n) = 1) ∧
    (∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ k ≤ realPQ 2 (oneSubExpSeq n)) := by
  refine' ⟨ _, _, _ ⟩ <;> norm_num [ realPQ, realGauss ];
  · exact fun n hn => ⟨ sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by norm_num, sub_lt_self _ <| Real.exp_pos _ ⟩;
  · intro n hn
    have h_inv : realGaussIter 1 (oneSubExpSeq n) = (1 - Real.exp (-(n : ℝ)))⁻¹ := by
      rw [ show oneSubExpSeq n = 1 - Real.exp ( -n : ℝ ) by rfl, realGaussIter_succ_fract ] ; norm_num [ hn ];
      positivity
    rw [h_inv];
    norm_num [ Int.floor_eq_iff ];
    exact ⟨ by rw [ le_inv_comm₀ ] <;> norm_num <;> linarith [ Real.exp_pos ( -n : ℝ ), Real.exp_lt_one_iff.mpr ( show ( -n : ℝ ) < 0 by norm_num ; linarith ) ], by rw [ inv_lt_comm₀ ] <;> norm_num <;> linarith [ Real.exp_pos ( -n : ℝ ), Real.exp_lt_one_iff.mpr ( show ( -n : ℝ ) < 0 by norm_num ; linarith ), show ( Real.exp ( -n : ℝ ) ) < 1 / 2 by have := Real.exp_neg_one_lt_d9 ; norm_num1 at * ; rw [ show ( -n : ℝ ) = -1 + ( -n + 1 ) by ring, Real.exp_add ] ; nlinarith [ Real.exp_pos ( -1 : ℝ ), Real.exp_pos ( -n + 1 : ℝ ), Real.exp_le_one_iff.mpr ( show ( -n + 1 : ℝ ) ≤ 0 by linarith [ show ( n : ℝ ) ≥ 1 by norm_cast ] ) ] ] ⟩;
  · intro k
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ k ≤ Real.exp (n : ℝ) - 1 := by
      have h_exp_bound : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / Real.exp n) Filter.atTop (nhds 0) := by
        simpa [ Real.exp_neg ] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k |> Filter.Tendsto.comp <| tendsto_natCast_atTop_atTop;
      exact Filter.eventually_atTop.mp ( h_exp_bound.eventually ( gt_mem_nhds <| show 0 < 1 / 2 by norm_num ) ) |> fun ⟨ N, hN ⟩ ↦ ⟨ N + 1, fun n hn ↦ by have := hN n ( by linarith ) ; rw [ div_lt_iff₀ <| Real.exp_pos _ ] at this; nlinarith [ Real.add_one_le_exp n, show ( n : ℝ ) ≥ 1 by norm_cast; linarith ] ⟩;
    -- For n ≥ 1, we have realGaussIter 2 (oneSubExpSeq n) = exp(n) - 1.
    have h_gauss_iter : ∀ n ≥ 1, realGaussIter 2 (oneSubExpSeq n) = Real.exp (n : ℝ) - 1 := by
      intro n hn
      have h_gauss_iter : realGaussIter 1 (oneSubExpSeq n) = 1 / (1 - Real.exp (-(n : ℝ))) := by
        convert realGaussIter_succ_fract _ _ using 1;
        unfold oneSubExpSeq; norm_num [ Int.fract_eq_iff ] ;
        rw [ eq_comm, Int.fract_eq_iff ] ; norm_num;
        exact ⟨ Real.exp_pos _, 0, by norm_num ⟩;
      rw [ show realGaussIter 2 ( oneSubExpSeq n ) = ( realGaussIter 1 ( oneSubExpSeq n ) - ⌊realGaussIter 1 ( oneSubExpSeq n ) ⌋ ) ⁻¹ from ?_ ];
      · -- Since $0 < \exp(-n) < 1$, we have $\lfloor \frac{1}{1 - \exp(-n)} \rfloor = 1$.
        have h_floor : ⌊1 / (1 - Real.exp (-n))⌋ = 1 := by
          norm_num [ Int.floor_eq_iff ];
          field_simp;
          rw [ le_div_iff₀, div_lt_iff₀ ] <;> norm_num [ Real.exp_pos ];
          · exact ⟨ Real.exp_nonneg _, by have := Real.exp_neg_one_lt_d9; norm_num1 at *; linarith [ Real.exp_le_exp.2 ( show ( -n : ℝ ) ≤ -1 by linarith [ show ( n : ℝ ) ≥ 1 by norm_cast ] ) ] ⟩;
          · linarith;
          · linarith;
        simp_all +decide [ Real.exp_neg ];
        field_simp;
        rw [ div_sub_one, div_div_eq_mul_div, div_eq_iff ] <;> nlinarith [ Real.add_one_le_exp n, show ( n : ℝ ) ≥ 1 by norm_cast, mul_div_cancel₀ ( Real.exp n ) ( show ( Real.exp n - 1 ) ≠ 0 by exact sub_ne_zero_of_ne <| by norm_num; linarith ) ];
      · convert realGaussIter_succ_fract _ _ using 1;
    exact ⟨ N + 1, fun n hn => by rw [ h_gauss_iter n ( by linarith ) ] ; exact_mod_cast Int.le_floor.2 ( mod_cast hN n ( by linarith ) ) ⟩

/-! ## Group C: the proposed three-term `R_N` hypothesis is insufficient -/

/-- The displayed three-term truncation with an allowed negative `n⁻⁵` error. -/
noncomputable def rnThreeTermCounterexample (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    1 / (2 * (n : ℝ)^2) - 1 / (2 * (n : ℝ)^3) + 1 / (4 * (n : ℝ)^4) -
      1 / (n : ℝ)^5

/-- This counterexample satisfies exactly the requested `O(N⁻⁵)` three-term
hypothesis. -/
theorem rnThreeTermCounterexample_has_expansion :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |rnThreeTermCounterexample n -
        (1 / (2 * (n : ℝ)^2) - 1 / (2 * (n : ℝ)^3) +
          1 / (4 * (n : ℝ)^4))| ≤ C / (n : ℝ)^5 := by
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  simp [rnThreeTermCounterexample, show n ≠ 0 by omega, abs_of_nonneg]

/-
Nevertheless its first partial quotient is eventually not `2N²+2N`.
Thus Proposition C.2 as requested with only an `O(N⁻⁵)` remainder is false;
an additional coefficient/sign condition is already needed for the depth-one
floor, before the advertised depth-three clause.
-/
theorem rnThreeTermCounterexample_refutes_PQ1 :
    ∀ᶠ n : ℕ in atTop,
      realPQ 1 (rnThreeTermCounterexample n) ≠
        (2 * (n : ℝ)^2 + 2 * n : ℝ) := by
  refine' Filter.eventually_atTop.mpr ⟨ 8, fun n hn => _ ⟩ ; rw [ realPQ ];
  rw [ show realGaussIter 1 ( rnThreeTermCounterexample n ) = 1 / ( rnThreeTermCounterexample n - ⌊rnThreeTermCounterexample n⌋ ) from ?_ ];
  · rw [ show ⌊rnThreeTermCounterexample n⌋ = 0 from ?_ ];
    · unfold rnThreeTermCounterexample; norm_num; ring_nf;
      split_ifs <;> norm_cast ; norm_num;
      · linarith;
      · rw [ Int.floor_eq_iff ] ; norm_num ; ring_nf ; norm_num;
        intro h; rw [ inv_eq_one_div, le_div_iff₀ ] at * <;> norm_num [ Rat.divInt_eq_div ] at *;
        · field_simp at *;
          nlinarith [ ( by norm_cast : ( 8 : ℝ ) ≤ n ), pow_pos ( by positivity : 0 < ( n : ℝ ) ) 3, pow_pos ( by positivity : 0 < ( n : ℝ ) ) 4 ];
        · field_simp;
          nlinarith [ ( by norm_cast : ( 8 : ℝ ) ≤ n ) ];
        · field_simp;
          nlinarith [ ( by norm_cast : ( 8 : ℝ ) ≤ n ) ];
    · unfold rnThreeTermCounterexample; norm_num [ Int.floor_eq_iff ];
      field_simp;
      exact ⟨ by rw [ if_neg ( by linarith ) ] ; exact div_nonneg ( by nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, sq ( n ^ 2 : ℝ ) ] ) ( by positivity ), by rw [ if_neg ( by linarith ) ] ; rw [ div_lt_iff₀ ( by positivity ) ] ; nlinarith [ show ( n : ℝ ) ≥ 8 by norm_cast, sq ( n ^ 2 : ℝ ) ] ⟩;
  · unfold rnThreeTermCounterexample; norm_num [ show n ≠ 0 by linarith ] ;
    rw [ realGaussIter_succ_fract ];
    rfl

end QPCF

#print axioms QPCF.proposition_C_one_sub_exp
#print axioms QPCF.rnThreeTermCounterexample_has_expansion
#print axioms QPCF.rnThreeTermCounterexample_refutes_PQ1