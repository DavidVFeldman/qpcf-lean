import Forward.Reduction
import RequestProject.QPCF.FormalStabilityFull

/-!
# Formal continued-fraction rigidity

Part 1 of the analytic layer: the explicit finite-depth rigidity budget, its
stabilization on a profinite cylinder, and the exact deviation order after a
terminating complete quotient.
-/

namespace QPCF

set_option autoImplicit false

open HahnSeries
open scoped BigOperators LaurentSeries

/-- Complete quotient at depth `j`. -/
noncomputable abbrev cq (L : ℚ⸨X⸩) (j : ℕ) : ℚ⸨X⸩ := gaussIter j L

/-- The valuation statement `ord h ≥ b`, with the mathematically standard convention
`ord 0 = +∞`.  Mathlib's integer-valued `HahnSeries.order` instead assigns `0` to zero,
so this disjunction is necessary in statements that include equality (notably L1a at
`z = t`). -/
def OrderAtLeast (h : ℚ⸨X⸩) (b : ℤ) : Prop := h = 0 ∨ b ≤ h.order

/-- The order of the depth-`j` fractional part. -/
noncomputable def rigidityOrder (L : ℚ⸨X⸩) (j : ℕ) : ℤ := (fFract L j).order

/-- Explicit rigidity budget `β_m(L) = 1 + 2 ∑_{j<m} s_j(L)`. -/
noncomputable def rigidityBudget (L : ℚ⸨X⸩) (m : ℕ) : ℤ :=
  1 + 2 * ∑ j ∈ Finset.range m, rigidityOrder L j

/-- Remaining budget at depth `j`. -/
noncomputable def rigidityRemainder (L : ℚ⸨X⸩) (m j : ℕ) : ℤ :=
  rigidityBudget L m - 2 * ∑ i ∈ Finset.range j, rigidityOrder L i

/-- Non-degeneracy below depth `m`. Complete quotients themselves are total in this
formalization; the substantive definedness condition is that every inversion below
`m` has nonzero denominator. -/
def CFNondegThrough (L : ℚ⸨X⸩) (m : ℕ) : Prop :=
  ∀ j < m, fFract L j ≠ 0

/-- Full per-depth conclusion of the rigidity lemma. -/
def RigidityAt (L L' : ℚ⸨X⸩) (m j : ℕ) : Prop :=
  fFloor L' j = fFloor L j ∧
  OrderAtLeast (cq L' j - cq L j) (rigidityRemainder L m j) ∧
  1 ≤ rigidityRemainder L m j

/-! ## Valuation and budget helpers -/

lemma floor_eq_of_orderAtLeast_one (x y : ℚ⸨X⸩)
    (h : OrderAtLeast (x - y) 1) :
    (fieldLaurentGauss ℚ).floor x = (fieldLaurentGauss ℚ).floor y := by
  -- By definition of floor, if the order of x - y is at least 1, then the floor of x is equal to the floor of y.
  have h_floor_eq : ∀ k : ℤ, k < 1 → x.coeff k = y.coeff k := by
    cases h;
    · simp_all +decide [ sub_eq_zero ];
    · intro k hk;
      have h_coeff_zero : (x - y).coeff k = 0 := by
        exact HahnSeries.coeff_eq_zero_of_lt_order ( lt_of_lt_of_le hk ‹_› );
      exact eq_of_sub_eq_zero ( by simpa [ HahnSeries.coeff_sub ] using h_coeff_zero );
  ext k; by_cases hk : k < 1 <;> simp_all +decide [ fieldLaurentGauss, fieldLaurentFloor ] ;

lemma fract_sub_eq_of_floor_eq (x y : ℚ⸨X⸩)
    (h : (fieldLaurentGauss ℚ).floor x = (fieldLaurentGauss ℚ).floor y) :
    (fieldLaurentGauss ℚ).fract x - (fieldLaurentGauss ℚ).fract y = x - y := by
  unfold GaussStructure.fract; aesop;

lemma order_eq_of_orderAtLeast_gt {x e : ℚ⸨X⸩} {s b : ℤ}
    (hx : x ≠ 0) (hxs : x.order = s) (he : OrderAtLeast e b) (hsb : s < b) :
    x + e ≠ 0 ∧ (x + e).order = s := by
  cases eq_or_ne e 0 <;> simp_all +decide [ OrderAtLeast ];
  have h_order : (x + e).orderTop = x.orderTop := by
    rw [ HahnSeries.orderTop_add_eq_left ];
    rw [ HahnSeries.orderTop, HahnSeries.orderTop ] at *;
    simp_all +decide [ order ];
    linarith;
  cases eq_or_ne ( x + e ) 0 <;> simp_all +decide [ order_eq_orderTop_of_ne_zero ];
  · rw [ eq_comm, HahnSeries.orderTop_eq_top ] at h_order ; aesop;
  · convert h_order using 1;
    rw [ ← HahnSeries.order_eq_orderTop_of_ne_zero ‹x + e ≠ 0›, ← HahnSeries.order_eq_orderTop_of_ne_zero hx ] ; aesop

lemma inv_sub_inv_orderAtLeast {x y : ℚ⸨X⸩} {b s : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hox : x.order = s) (hoy : y.order = s)
    (hd : OrderAtLeast (x - y) b) :
    OrderAtLeast (x⁻¹ - y⁻¹) (b - 2 * s) := by
  by_cases hxy : x - y = 0;
  · simp_all +decide [ sub_eq_zero ];
    exact Or.inl rfl;
  · have h_order : OrderAtLeast (x⁻¹ * y⁻¹) (-2 * s) := by
      have h_order : OrderAtLeast (x⁻¹) (-s) ∧ OrderAtLeast (y⁻¹) (-s) := by
        exact ⟨ Or.inr ( by rw [ order_laurent_inv x hx, hox ] ), Or.inr ( by rw [ order_laurent_inv y hy, hoy ] ) ⟩;
      rcases h_order with ⟨ hx | hx, hy | hy ⟩ <;> simp_all +decide [ two_mul, OrderAtLeast ];
      linarith;
    have h_order : OrderAtLeast (-(x - y) * (x⁻¹ * y⁻¹)) (b - 2 * s) := by
      have h_order : OrderAtLeast (-(x - y)) b := by
        cases hd <;> simp_all +decide [ OrderAtLeast ];
        rw [ show y - x = - ( x - y ) by ring, order_neg ] ; aesop;
      cases h_order <;> cases ‹OrderAtLeast ( x⁻¹ * y⁻¹ ) ( -2 * s ) › <;> simp_all +decide [ OrderAtLeast ];
      rw [ order_mul_eq ] <;> simp_all +decide [ sub_eq_iff_eq_add ];
      · exact Or.inr ( by linarith );
      · tauto;
    grind

lemma rigidityRemainder_zero (L : ℚ⸨X⸩) (m : ℕ) :
    rigidityRemainder L m 0 = rigidityBudget L m := by
  unfold rigidityRemainder; norm_num;

lemma rigidityRemainder_succ (L : ℚ⸨X⸩) (m j : ℕ) :
    rigidityRemainder L m (j + 1) =
      rigidityRemainder L m j - 2 * rigidityOrder L j := by
  unfold rigidityRemainder rigidityBudget;
  rw [ Finset.sum_range_succ ] ; ring

lemma rigidityRemainder_pos (L : ℚ⸨X⸩) (m j : ℕ)
    (hnd : CFNondegThrough L m) (hj : j ≤ m) :
    1 ≤ rigidityRemainder L m j := by
  -- Since $j \leq m$, we can apply the definition of `rigidityRemainder` and `rigidityBudget`.
  have h_remainder : rigidityRemainder L m j = 1 + 2 * (∑ i ∈ Finset.Ico j m, rigidityOrder L i) := by
    unfold rigidityRemainder rigidityBudget;
    rw [ ← Finset.sum_range_add_sum_Ico _ hj ] ; ring;
  -- Since each term in the sum is at least 1, the sum itself is at least 0.
  have h_sum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico j m, rigidityOrder L i := by
    exact Finset.sum_nonneg fun i hi => le_trans zero_le_one ( QPCF.order_fract_ge_one ( hnd i ( by linarith [ Finset.mem_Ico.mp hi ] ) ) );
  grind

lemma rigidityRemainder_gt_twice (L : ℚ⸨X⸩) (m j : ℕ)
    (hnd : CFNondegThrough L m) (hj : j < m) :
    2 * rigidityOrder L j < rigidityRemainder L m j := by
  have h_rigidityRemainder_pos : rigidityRemainder L m j = 1 + 2 * ∑ i ∈ Finset.Ico j m, rigidityOrder L i := by
    unfold rigidityRemainder rigidityBudget;
    rw [ ← Finset.sum_range_add_sum_Ico _ hj.le ] ; ring;
  rw [ Finset.Ico_eq_cons_Ioo ( by linarith ), Finset.sum_cons ] at h_rigidityRemainder_pos;
  linarith [ show 0 ≤ ∑ x ∈ Finset.Ioo j m, rigidityOrder L x from Finset.sum_nonneg fun x hx => by exact le_trans ( by norm_num ) ( order_fract_ge_one ( hnd x ( by linarith [ Finset.mem_Ioo.mp hx ] ) ) ) ]

/-
L1 (Lemma 4.1): explicit-budget rigidity of formal continued fractions.
-/
theorem cf_rigidity_L1 (L L' : ℚ⸨X⸩) (m : ℕ)
    (hnd : CFNondegThrough L m)
    (hclose : OrderAtLeast (L' - L) (rigidityBudget L m)) :
    (∀ j ≤ m, RigidityAt L L' m j) ∧
    (∀ j < m, fFract L' j ≠ 0 ∧ rigidityOrder L' j = rigidityOrder L j) := by
  -- Apply the induction hypothesis to obtain the required properties for all j ≤ m.
  have h_ind : ∀ j ≤ m, RigidityAt L L' m j := by
    intro j hj
    induction' j with j ih;
    · refine' ⟨ _, _, _ ⟩;
      · apply floor_eq_of_orderAtLeast_one;
        refine' Or.imp id ( fun h => _ ) hclose;
        refine' le_trans _ h;
        exact rigidityRemainder_pos L m 0 hnd ( by linarith ) |> le_trans <| by norm_num [ rigidityRemainder_zero ] ;
      · exact rigidityRemainder_zero L m ▸ hclose;
      · exact rigidityRemainder_pos L m 0 hnd ( by linarith );
    · have h_ind : fFloor L' j = fFloor L j ∧ OrderAtLeast (cq L' j - cq L j) (rigidityRemainder L m j) ∧ 1 ≤ rigidityRemainder L m j := by
        exact ih ( Nat.le_of_succ_le hj );
      have h_fract : fFract L' j ≠ 0 ∧ (fFract L' j).order = (fFract L j).order := by
        have h_fract : fFract L' j = fFract L j + (cq L' j - cq L j) := by
          have h_fract : fFract L' j - fFract L j = cq L' j - cq L j := by
            exact fract_sub_eq_of_floor_eq _ _ h_ind.1;
          rw [ ← h_fract, add_sub_cancel ];
        have := order_eq_of_orderAtLeast_gt ( show fFract L j ≠ 0 from hnd j hj ) ( show ( fFract L j ).order = rigidityOrder L j from rfl ) h_ind.2.1 ( by linarith [ rigidityRemainder_gt_twice L m j hnd ( by linarith ) ] ) ; aesop;
      have h_inv : OrderAtLeast (cq L' (j + 1) - cq L (j + 1)) (rigidityRemainder L m (j + 1)) := by
        convert inv_sub_inv_orderAtLeast h_fract.1 ( show fFract L j ≠ 0 from hnd j ( Nat.lt_of_succ_le hj ) ) h_fract.2 rfl _ using 1;
        convert congr_arg₂ ( · - · ) ( fFract_inv_eq L' j ) ( fFract_inv_eq L j ) using 1;
        convert rigidityRemainder_succ L m j using 1;
        convert h_ind.2.1 using 1;
        convert fract_sub_eq_of_floor_eq _ _ _ using 1;
        exact h_ind.1;
      have h_floor : (fieldLaurentGauss ℚ).floor (cq L' (j + 1)) = (fieldLaurentGauss ℚ).floor (cq L (j + 1)) := by
        apply floor_eq_of_orderAtLeast_one;
        exact h_inv.imp ( fun h => by
          exact h ) fun h => by
          exact le_trans ( rigidityRemainder_pos L m ( j + 1 ) hnd ( by linarith ) ) h;
      exact ⟨ h_floor, h_inv, rigidityRemainder_pos L m ( j + 1 ) hnd ( by linarith ) ⟩;
  refine' ⟨ h_ind, fun j hj => _ ⟩
  obtain ⟨h_floor, h_order, h_remainder⟩ := h_ind j (Nat.le_of_lt hj)
  generalize_proofs at *;
  have h_fract_nonzero : fFract L' j ≠ 0 ∧ (fFract L' j).order = (fFract L j).order := by
    have h_fract_eq : fFract L' j = fFract L j + (cq L' j - cq L j) := by
      have h_fract_eq : (fieldLaurentGauss ℚ).fract (cq L' j) - (fieldLaurentGauss ℚ).fract (cq L j) = cq L' j - cq L j := by
        apply fract_sub_eq_of_floor_eq; exact h_floor;
      exact eq_add_of_sub_eq' h_fract_eq
    have h_fract_nonzero : fFract L j ≠ 0 ∧ (fFract L j).order = rigidityOrder L j := by
      exact ⟨ hnd j hj, rfl ⟩
    generalize_proofs at *;
    have := order_eq_of_orderAtLeast_gt h_fract_nonzero.1 h_fract_nonzero.2 h_order ( by linarith [ rigidityRemainder_gt_twice L m j hnd hj ] ) ; aesop;
  generalize_proofs at *;
  exact h_fract_nonzero

lemma continuous_cylinder_orderAtLeast (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) (b : ℤ) :
    ∃ M : ℕ, ∀ z : ZHat, ZHat.proj M z = ZHat.proj M t →
      OrderAtLeast (F z - F t) b := by
  -- Use order_uniform_bound to get Lb with every F z coefficient zero below Lb.
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℤ, ∀ z : ZHat, ∀ k : ℤ, k < Lb → (F z).coeff k = 0 := by
    convert QPCF.order_uniform_bound F using 1;
  -- Use coeff_uniform_level_range to get M such that F z and F t agree on coefficients in [Lb, b).
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z : ZHat, (ZHat.proj M) z = (ZHat.proj M) t → ∀ k : ℤ, Lb ≤ k → k ≤ b → (F z).coeff k = (F t).coeff k := by
    have := QPCF.coeff_uniform_level_range F ( Lb ) ( b );
    exact ⟨ this.choose, fun z hz k hk₁ hk₂ => this.choose_spec k hk₁ hk₂ z t hz ⟩;
  use M;
  intro z hz
  by_cases hF : F z - F t = 0;
  · exact Or.inl hF;
  · right;
    rw [ HahnSeries.le_order_iff_forall ];
    · intro j hj;
      by_cases hjLb : j < Lb;
      · simp +decide [ hLb z j hjLb, hLb t j hjLb ];
      · simp +decide [ hM z hz j ( le_of_not_gt hjLb ) hj.le ];
    · assumption

/-
L1a (Corollary 4.2): finite-depth rigidity is constant on a sufficiently deep
profinite cylinder, including the per-depth remaining-budget estimate.
-/
theorem cf_rigidity_L1a (F : C(ZHat, ℚ⸨X⸩)) (t : ZHat) (m : ℕ)
    (hnd : CFNondegThrough (F t) m) :
    ∃ M : ℕ, ∀ z : ZHat, ZHat.proj M z = ZHat.proj M t →
      (∀ j ≤ m, RigidityAt (F t) (F z) m j) ∧
      (∀ j < m, fFract (F z) j ≠ 0 ∧
        rigidityOrder (F z) j = rigidityOrder (F t) j) := by
  obtain ⟨ M, hM ⟩ := continuous_cylinder_orderAtLeast F t ( rigidityBudget ( F t ) m );
  exact ⟨ M, fun z hz => cf_rigidity_L1 _ _ _ hnd ( hM z hz ) ⟩

lemma cf_deviation_exact (L L' : ℚ⸨X⸩) (m : ℕ) (K : ℤ)
    (hnd : CFNondegThrough L m) (hne : L' ≠ L)
    (hexact : (L' - L).order = K)
    (hbudget : rigidityBudget L m ≤ K) :
    ∀ j ≤ m, cq L' j - cq L j ≠ 0 ∧
      (cq L' j - cq L j).order =
        K - 2 * ∑ i ∈ Finset.range j, rigidityOrder L i := by
  intro j hj;
  induction' j with j ih;
  · simp_all +decide [ sub_eq_iff_eq_add ];
  · have h_floor_eq : (fieldLaurentGauss ℚ).floor (cq L' j) = (fieldLaurentGauss ℚ).floor (cq L j) := by
      have := cf_rigidity_L1 L L' m hnd ?_;
      · exact this.1 j ( Nat.le_of_succ_le hj ) |>.1;
      · exact Or.inr ( by linarith );
    have h_fract_eq : (fieldLaurentGauss ℚ).fract (cq L' j) - (fieldLaurentGauss ℚ).fract (cq L j) = cq L' j - cq L j := by
      exact fract_sub_eq_of_floor_eq (cq L' j) (cq L j) h_floor_eq;
    have h_fract_ne_zero : (fieldLaurentGauss ℚ).fract (cq L j) ≠ 0 ∧ (fieldLaurentGauss ℚ).fract (cq L' j) ≠ 0 ∧ order ((fieldLaurentGauss ℚ).fract (cq L j)) = rigidityOrder L j ∧ order ((fieldLaurentGauss ℚ).fract (cq L' j)) = rigidityOrder L j := by
      have := cf_rigidity_L1 L L' m hnd (by
      exact Or.inr ( by linarith ));
      exact ⟨ hnd j hj, this.2 j hj |>.1, rfl, this.2 j hj |>.2 ⟩;
    have h_inv_diff : cq L' (j + 1) - cq L (j + 1) = - (cq L' j - cq L j) * ((fieldLaurentGauss ℚ).fract (cq L' j))⁻¹ * ((fieldLaurentGauss ℚ).fract (cq L j))⁻¹ := by
      have h_inv_diff : cq L' (j + 1) - cq L (j + 1) = ((fieldLaurentGauss ℚ).fract (cq L' j))⁻¹ - ((fieldLaurentGauss ℚ).fract (cq L j))⁻¹ := by
        exact congr_arg₂ _ ( fFract_inv_eq _ _ ) ( fFract_inv_eq _ _ );
      grind;
    simp_all +decide [ Finset.sum_range_succ ];
    rw [ order_mul_eq, order_mul_eq ];
    · rw [ order_laurent_inv, order_laurent_inv ] ; simp_all +decide [ sub_eq_iff_eq_add ] ; ring;
      · rw [ show cq L j - cq L' j = - ( cq L' j - cq L j ) by ring, order_neg ] ; simp_all +decide [ sub_eq_iff_eq_add ] ; ring;
        exact ⟨ Ne.symm ( ih ( Nat.le_of_lt hj ) |>.1 ), by rw [ ih ( Nat.le_of_lt hj ) |>.2, mul_comm ] ⟩;
      · tauto;
      · tauto;
    · exact fun h => ih ( Nat.le_of_lt hj ) |>.1 ( by linear_combination' -h );
    · aesop;
    · simp_all +decide [ sub_eq_iff_eq_add ];
      exact Ne.symm ( ih ( Nat.le_of_lt hj ) |>.1 );
    · aesop

/-
L1b (Corollary 4.3): exact deviation order after a terminating quotient.  The final
identity is the Laurent-polynomial degree formula: the next floor has pole degree equal
to the transported deviation order.
-/
theorem cf_rigidity_L1b (L L' : ℚ⸨X⸩) (d : ℕ) (K : ℤ)
    (hnd : CFNondegThrough L d)
    (hterm : fFract L d = 0)
    (hne : L' ≠ L)
    (hexact : (L' - L).order = K)
    (hbudget : rigidityBudget L d ≤ K) :
    (∀ j ≤ d, RigidityAt L L' d j) ∧
    fFract L' d ≠ 0 ∧
    (fFract L' d).order = K - 2 * ∑ j ∈ Finset.range d, rigidityOrder L j ∧
    fFloor L' (d + 1) ≠ 0 ∧
    -(fFloor L' (d + 1)).order =
      K - 2 * ∑ j ∈ Finset.range d, rigidityOrder L j := by
  obtain ⟨h_rigidity, h_fract⟩ := cf_rigidity_L1 L L' d hnd (by
  exact Or.inr ( by linarith ));
  have h_fract_order : fFract L' d ≠ 0 ∧ (fFract L' d).order = K - 2 * ∑ j ∈ Finset.range d, rigidityOrder L j := by
    obtain ⟨h_floor, h_order, h_rigidity⟩ := h_rigidity d (Nat.le_refl d);
    grind +suggestions;
  have h_floor_order : (fFloor L' (d + 1)).order = (fFract L' d)⁻¹.order := by
    convert order_floor_eq_of_order_nonpos _ _ using 1;
    · rw [ fFract_inv_eq ];
    · rw [ fFract_inv_eq ] ; aesop;
    · rw [ fFract_inv_eq ];
      rw [ order_laurent_inv ] <;> norm_num [ h_fract_order ];
      linarith [ show rigidityBudget L d = 1 + 2 * ∑ j ∈ Finset.range d, rigidityOrder L j from rfl ];
  have h_floor_order : (fFract L' d)⁻¹ ≠ 0 ∧ (fFract L' d)⁻¹.order = - (fFract L' d).order := by
    exact ⟨ inv_ne_zero h_fract_order.1, order_laurent_inv _ h_fract_order.1 ⟩;
  have h_floor_order : fFloor L' (d + 1) ≠ 0 := by
    intro h; simp_all +decide ;
    have := rigidityRemainder_pos L d d hnd ( by linarith ) ; norm_num [ rigidityRemainder ] at this ; linarith;
  grind

end QPCF