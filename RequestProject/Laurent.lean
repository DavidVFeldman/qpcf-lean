import Mathlib
import RequestProject.Continuants
import RequestProject.PolyCont
import RequestProject.Setup

/-!
# Formal Laurent series (§5 of the document)

We work in `ℚ⸨X⸩ = LaurentSeries ℚ` (the field `ℚ((t))`), whose order/valuation and
completeness are supplied by Mathlib (`CompleteSpace (LaurentSeries ℚ)`), discharging
Axiom 6.2.

We build the reciprocal-substitution ring homomorphism `iota : ℚ[X] → ℚ⸨X⸩`
(`P ↦ P(1/t)`), the convergents `L_m = P_m(1/t)/Q_m(1/t)`, prove the consecutive-gap
order formula (Lemma 5.5), the ultrametric Cauchy criterion (Lemma 5.3) and the
existence of the governing series `F` (Proposition 5.6).
-/

namespace ConverseGov

open scoped Classical
open HahnSeries Polynomial Filter

set_option maxHeartbeats 1000000

/-! ### The reciprocal substitution `X ↦ t⁻¹` -/

/-- `t⁻¹`, the image of `X` under the reciprocal substitution. -/
noncomputable def tinv : LaurentSeries ℚ := HahnSeries.single (-1) 1

/-- The ring homomorphism `ℚ[X] → ℚ⸨X⸩`, `P ↦ P(1/t)`. -/
noncomputable def iota : Polynomial ℚ →+* LaurentSeries ℚ := (Polynomial.aeval tinv).toRingHom

lemma algMap_single (a : ℚ) : (algebraMap ℚ (LaurentSeries ℚ)) a = HahnSeries.single (0:ℤ) a := by
  have h := HahnSeries.algebraMap_apply (Γ := ℤ) (R := ℚ) (A := ℚ) (r := a)
  rw [HahnSeries.C_apply] at h; simpa using h

lemma iota_monomial (a : ℚ) (i : ℕ) :
    iota (Polynomial.monomial i a) = HahnSeries.single (-(i:ℤ)) a := by
  show (Polynomial.aeval tinv) (Polynomial.monomial i a) = _
  rw [aeval_monomial, tinv, single_pow, algMap_single, HahnSeries.single_mul_single]; simp

lemma iota_coeff_neg (P : Polynomial ℚ) (i : ℕ) : (iota P).coeff (-(i:ℤ)) = P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial j a =>
      rw [iota_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
      by_cases h : i = j <;> simp [h] ; omega

lemma iota_coeff_pos (P : Polynomial ℚ) (k : ℤ) (hk : 0 < k) : (iota P).coeff k = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial j a =>
      rw [iota_monomial, HahnSeries.coeff_single]
      have : k ≠ -(j:ℤ) := by omega
      simp [this]

lemma iota_ne_zero {P : Polynomial ℚ} (hP : P ≠ 0) : iota P ≠ 0 := by
  intro h; apply hP; ext i
  have := iota_coeff_neg P i; rw [h] at this; simpa using this.symm

lemma iota_coeff_eq (P : Polynomial ℚ) (k : ℤ) (hk : k ≤ 0) :
    (iota P).coeff k = P.coeff (-k).toNat := by
  have hk' : k = -(((-k).toNat : ℤ)) := by omega
  calc (iota P).coeff k = (iota P).coeff (-(((-k).toNat:ℤ))) := by rw [← hk']
    _ = P.coeff (-k).toNat := iota_coeff_neg P _

lemma iota_order {P : Polynomial ℚ} (hP : P ≠ 0) : (iota P).order = -(P.natDegree : ℤ) := by
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero (g := -(P.natDegree : ℤ))
    rw [iota_coeff_neg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
  · by_contra h
    push_neg at h
    have hcoeff := HahnSeries.coeff_order_ne_zero (iota_ne_zero hP)
    have hle0 : (iota P).order ≤ 0 :=
      le_of_lt (lt_of_lt_of_le h (neg_nonpos.mpr (Nat.cast_nonneg _)))
    rw [iota_coeff_eq _ _ hle0] at hcoeff
    exact hcoeff (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

/-! ### Valuation vs. order -/

/-- The valuation is `exp(-order)` (order laws 5.1–5.2 packaged for `ℚ⸨X⸩`). -/
theorem v_eq_exp_neg_order (x : LaurentSeries ℚ) (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (- x.order) := by
  have hne : Valued.v x ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hx
  have hle : Valued.v x ≤ WithZero.exp (- x.order) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]; intro k hk
    exact HahnSeries.coeff_eq_zero_of_lt_order hk
  have hgt : ¬ Valued.v x ≤ WithZero.exp (-(x.order + 1)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]; push_neg
    exact ⟨x.order, by omega, HahnSeries.coeff_order_ne_zero hx⟩
  set j := (Valued.v x).log with hj
  have hexp : WithZero.exp j = Valued.v x := WithZero.exp_log hne
  rw [← hexp] at hle hgt ⊢
  rw [WithZero.exp_le_exp] at hle; rw [WithZero.exp_le_exp] at hgt; push_neg at hgt
  have : j = - x.order := by omega
  rw [this]

/-- `v(iota P) = exp(deg P)`; in particular `iota (kC p m)` has valuation `exp(e_m)`. -/
lemma v_iota {P : Polynomial ℚ} (hP : P ≠ 0) :
    Valued.v (iota P) = WithZero.exp (P.natDegree : ℤ) := by
  rw [v_eq_exp_neg_order _ (iota_ne_zero hP), iota_order hP, neg_neg]

/-
If `v x < exp(m+1)` then `v x ≤ exp m` (values live on `exp ℤ ∪ {0}`).
-/
lemma v_lt_exp_succ_le {x : LaurentSeries ℚ} {m : ℤ}
    (h : Valued.v x < WithZero.exp (m + 1)) : Valued.v x ≤ WithZero.exp m := by
  grind +suggestions

/-! ### The convergents `L_m` -/

variable {p : ℕ → Polynomial ℚ}

/-- `L_m = P_m(1/t) / Q_m(1/t) ∈ ℚ⸨X⸩`. -/
noncomputable def Lm (p : ℕ → Polynomial ℚ) (m : ℕ) : LaurentSeries ℚ :=
  iota (hC p m) / iota (kC p m)

lemma iota_kC_ne (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    iota (kC p m) ≠ 0 := iota_ne_zero (Q_ne_zero hlead m)

/-
**Lemma 5.5 (Consecutive convergent gap).** `v(L_{j+1} - L_j) = exp(-(e_{j+1}+e_j))`.
-/
lemma gap_v (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (j : ℕ) :
    Valued.v (Lm p (j + 1) - Lm p j) =
      WithZero.exp (-((edeg p (j + 1) : ℤ) + (edeg p j : ℤ))) := by
  -- By definition of $Lm$, we can write
  have hLm : Lm p (j + 1) - Lm p j = (iota (hC p (j + 1) * kC p j - hC p j * kC p (j + 1))) / (iota (kC p (j + 1)) * iota (kC p j)) := by
    convert div_sub_div _ _ _ _ using 1;
    · simp +decide [ mul_comm ];
    · exact iota_kC_ne hlead _;
    · exact ConverseGov.iota_kC_ne hlead j;
  -- By definition of $hC$ and $kC$, we know that $hC p (j + 1) * kC p j - hC p j * kC p (j + 1) = (-1)^{j+2}$.
  have h_det : hC p (j + 1) * kC p j - hC p j * kC p (j + 1) = (-1 : Polynomial ℚ) ^ (j + 2) := by
    convert ConverseGov.det_identity p ( j + 1 ) using 1;
  simp_all +decide [ edeg ];
  rw [ v_iota ( Q_ne_zero hlead j ), v_iota ( Q_ne_zero hlead ( j + 1 ) ) ]

/-! ### Ultrametric Cauchy criterion and existence of `F` (Lemma 5.3, Prop 5.6) -/

/-- `ℚ⸨X⸩` is a nonarchimedean additive group (its valuation topology has a basis of
open additive subgroups). -/
noncomputable instance : NonarchimedeanAddGroup (LaurentSeries ℚ) := by
  constructor
  intro U hU
  rw [Valued.mem_nhds_zero] at hU
  obtain ⟨γ, hγ⟩ := hU
  have hmem : ((Valued.v (R := LaurentSeries ℚ)).ltAddSubgroup γ : Set (LaurentSeries ℚ))
      ∈ nhds (0:LaurentSeries ℚ) := by
    rw [Valued.mem_nhds_zero]; exact ⟨γ, fun x hx => hx⟩
  exact ⟨⟨(Valued.v (R := LaurentSeries ℚ)).ltAddSubgroup γ,
      AddSubgroup.isOpen_of_mem_nhds _ hmem⟩, fun x hx => hγ hx⟩

/-
Convergence to `0` in `ℚ⸨X⸩` from valuation smallness.
-/
lemma tendsto_nhdsZero (g : ℕ → LaurentSeries ℚ)
    (h : ∀ γ : (WithZero (Multiplicative ℤ))ˣ,
        ∀ᶠ j in atTop, Valued.v (g j) < (γ : WithZero (Multiplicative ℤ))) :
    Tendsto g atTop (nhds 0) := by
  rw [ tendsto_nhds ];
  intro s hs hs0
  obtain ⟨γ, hγ⟩ : ∃ γ : (WithZero (Multiplicative ℤ))ˣ, {x : LaurentSeries ℚ | (Valued.v x : WithZero (Multiplicative ℤ)) < γ} ⊆ s := by
    convert Valued.mem_nhds_zero.mp ( hs.mem_nhds hs0 ) using 1;
  exact Filter.mem_of_superset ( h γ ) fun x hx => hγ hx

/-
**Lemma 5.3 (Ultrametric Cauchy criterion) applied to `L`.** `(L_m)` is Cauchy.
-/
lemma Lm_cauchy (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (hH2 : H2 p) :
    CauchySeq (Lm p) := by
  have h_tendsto_nhds_zero : Tendsto (fun j => Lm p (j + 1) - Lm p j) Filter.atTop (nhds 0) := by
    apply tendsto_nhdsZero;
    intro γ
    obtain ⟨g, hg⟩ : ∃ g : ℤ, (γ : WithZero (Multiplicative ℤ)) = WithZero.exp g := by
      rcases γ with ⟨ γ, γ_inv, hγ, hγ_inv ⟩ ; rcases γ with ( _ | γ ) ; rcases γ_inv with ( _ | γ_inv ) ; norm_cast at * ; aesop;
      exact ⟨ γ.toAdd, rfl ⟩;
    have h_deg_to_infty : Filter.Tendsto (fun m => (edeg p m : ℤ)) Filter.atTop Filter.atTop := by
      exact tendsto_natCast_atTop_atTop.comp ( deg_to_infty hlead hH2 );
    filter_upwards [ h_deg_to_infty.eventually_gt_atTop ( -g ) ] with j hj using by rw [ gap_v hlead j, hg ] ; exact WithZero.exp_lt_exp.mpr ( by linarith ) ;
  exact NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero h_tendsto_nhds_zero

/-
For `ℓ ≥ m`, `v(L_ℓ - L_m) ≤ exp(-(e_m + e_{m+1}))`.
-/
lemma v_diff_le (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (m : ℕ) :
    ∀ ℓ, m ≤ ℓ →
      Valued.v (Lm p ℓ - Lm p m) ≤ WithZero.exp (-((edeg p m : ℤ) + (edeg p (m+1) : ℤ))) := by
  -- We proceed by induction on ℓ.
  intro ℓ hℓ
  induction' hℓ with ℓ hℓ ih;
  · simp +decide [ Valued.v ];
  · convert le_trans _ ( max_le_iff.mpr ⟨ ?_, ih ⟩ ) using 1;
    rotate_left;
    exact WithZero.exp ( - ( edeg p ( ℓ + 1 ) + edeg p ℓ ) );
    · simp +zetaDelta at *;
      rw [ ← mul_inv, ← mul_inv ];
      rw [ ← WithZero.exp_add, ← WithZero.exp_add ];
      gcongr;
      · exact WithZero.zero_lt_coe _;
      · exact WithZero.exp_le_exp.mpr ( by linarith [ show edeg p m ≤ edeg p ℓ from Q_natDegree_mono hlead hℓ, show edeg p ( m + 1 ) ≤ edeg p ( ℓ + 1 ) from Q_natDegree_mono hlead ( Nat.succ_le_succ hℓ ) ] );
    · convert Valuation.map_add Valued.v ( Lm p ( ℓ + 1 ) - Lm p ℓ ) ( Lm p ℓ - Lm p m ) using 1;
      · rw [ sub_add_sub_cancel ];
      · rw [ gap_v hlead ℓ ]

/-
**Proposition 5.6 (The governing series exists).**
-/
lemma F_exists (hlead : ∀ m, 1 ≤ m → 0 < (p m).leadingCoeff) (hH2 : H2 p) :
    ∃ F : LaurentSeries ℚ,
      Tendsto (Lm p) atTop (nhds F) ∧
      ∀ m, ∀ k : ℤ, k < (edeg p m : ℤ) + (edeg p (m + 1) : ℤ) →
        F.coeff k = (Lm p m).coeff k := by
  by_contra h_contra; simp_all +decide [ ConverseGov.edeg ] ;
  obtain ⟨ F, hF ⟩ := cauchySeq_tendsto_of_complete ( Lm_cauchy hlead hH2 );
  obtain ⟨ m, k, hk, hk' ⟩ := h_contra F hF;
  -- By v_diff_le hlead m, we have Valued.v (F - Lm p m) ≤ WithZero.exp (-((edeg p m : ℤ) + (edeg p (m+1) : ℤ))).
  have h_val_diff : Valued.v (F - Lm p m) ≤ WithZero.exp (-((edeg p m : ℤ) + (edeg p (m+1) : ℤ))) := by
    -- By definition of $F$, we know that for any $\gamma > 0$, there exists an $N$ such that for all $n \geq N$, $v(Lm p n - F) < \gamma$.
    have h_gamma : ∀ γ : (WithZero (Multiplicative ℤ))ˣ, ∃ N : ℕ, ∀ n ≥ N, Valued.v (Lm p n - F) < (γ : WithZero (Multiplicative ℤ)) := by
      intro γ
      have h_gamma : ∀ᶠ n in atTop, Valued.v (Lm p n - F) < (γ : WithZero (Multiplicative ℤ)) := by
        have := hF.eventually ( Valued.mem_nhds.mpr ⟨ γ, fun x hx => hx ⟩ ) ; aesop;
      generalize_proofs at *; (
      exact Filter.eventually_atTop.mp h_gamma |> fun ⟨ N, hN ⟩ => ⟨ N, fun n hn => hN n hn ⟩)
    generalize_proofs at *; (
    obtain ⟨ N, hN ⟩ := h_gamma ( Units.mk0 ( WithZero.exp ( - ( edeg p m + edeg p ( m + 1 ) + 1 ) ) ) ( by simp +decide [ WithZero.exp_ne_zero ] ) ) ; specialize hN ( Max.max N m ) ( le_max_left _ _ ) ; simp_all +decide [ edeg ] ;
    have h_val : Valued.v (F - Lm p m) ≤ max (Valued.v (F - Lm p (max N m))) (Valued.v (Lm p (max N m) - Lm p m)) := by
      convert Valuation.map_add Valued.v ( F - Lm p ( Max.max N m ) ) ( Lm p ( Max.max N m ) - Lm p m ) using 1 ; ring!;
    generalize_proofs at *; (
    refine le_trans h_val <| max_le ?_ ?_ <;> simp_all +decide [ Valued.v ];
    · rw [ ← Valuation.map_sub_swap ] ; exact le_trans ( le_of_lt hN ) ( by simp +decide [ mul_assoc, mul_comm ] ) ;
    · convert v_diff_le hlead m ( max N m ) ( le_max_right _ _ ) using 1 ; simp +decide [ edeg ]))
  generalize_proofs at *; (
  exact hk' <| LaurentSeries.eq_coeff_of_valuation_sub_lt ℚ h_val_diff <| by simpa [ edeg ] using hk;)

end ConverseGov