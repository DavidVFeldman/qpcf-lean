import Forward.PerClass

/-!
# Case A of the general-family forward, on a class

This file formalizes **case A** of `forward_caseA_onclass.tex`: on a residue class where
the governing family's local value `L` is *irrational*, the partial quotients
`realPQ m (a n)` are integer-valued quasi-polynomials with the degree-growth
condition (C).

The composition reuses the existing single-series pipeline (`per_residue_stability`'s
composition of `formal_stability_i_governs_on`, `branch_tracking`,
`bfloorVal_eq_bfloorPoly_eval`) run on a class from *finite-order* governance
(`per_class_governsUpTo_on`).  Exactly two gaps:

* **Lemma 2.2** — the finite-order weakening of `formal_stability_i_governs_on`
  (`formal_stability_i_governs_on_finite`).  As for the crux, the governance
  hypothesis of `formal_stability_i_governs_on` is consumed at the *single* order
  `(Nsched 0 : ℤ) - 1`; weakening `GovernsOn` to `GovernsUpToOn K` for
  `K ≥ Nsched 0 - 1` is the sole change.
* **Lemma 3.1** — modulus alignment.  `per_class_governsUpTo_on` produces governance
  on the local-constancy class `{n % D = r}`; `branch_tracking` lands on the branch
  class `{n ≡ β.b J [MOD β.Ds J]}`.  We align by passing to the intersection (a common
  refinement `{n % D⋆ = r⋆}`) and restricting the coarser-class facts to it via
  `BigOpowOn`-restriction — keeping the evaluation point `n` throughout (no reindex).
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-! ## Reusable restriction helpers -/

/-- An `O`-bound along a class restricts to any subclass. -/
theorem BigOpowOn.subset {S S' : Set ℕ} {g : ℕ → ℝ} {e : ℤ} (hsub : S' ⊆ S)
    (h : BigOpowOn S g e) : BigOpowOn S' g e := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn hn' => hn (hsub hn')⟩

/-! ## Lemma 2.2 — finite-order on-class governance -/

/-- **On-class finite-order governance (Definition, spec §2).**
`GovernsUpToOn K S f a` asks that the on-class governance bound of `GovernsOn` hold
only for orders `N ≤ K`. -/
def GovernsUpToOn (K : ℤ) (S : Set ℕ) (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, N ≤ K → BigOpowOn S (fun n => a n - pval f N n) (-(N + 1))

/-- Full on-class governance implies finite-order on-class governance to every order. -/
theorem GovernsOn.governsUpToOn {S : Set ℕ} {f : ℚ⸨X⸩} {a : ℕ → ℝ}
    (h : GovernsOn S f a) (K : ℤ) : GovernsUpToOn K S f a := fun N _ => h N

/-- Finite-order on-class governance restricts to any subclass. -/
theorem GovernsUpToOn.subset {K : ℤ} {S S' : Set ℕ} {f : ℚ⸨X⸩} {a : ℕ → ℝ}
    (hsub : S' ⊆ S) (h : GovernsUpToOn K S f a) : GovernsUpToOn K S' f a :=
  fun N hN => (h N hN).subset hsub

/-- **Lemma 2.2 — finite-order weakening of the on-class keystone.**
`formal_stability_i_governs_on` with its governance hypothesis `GovernsOn S L a`
weakened to `GovernsUpToOn K S L a` for any `K ≥ Nsched 0 - 1`.

Established by reading `formal_stability_i_governs_on`: its governance hypothesis is
used in **exactly one place**, at the single order `(Nsched 0 : ℤ) - 1`, producing the
base bound `|a n - pval L (Nsched 0 - 1) n| ≤ C₀ / n ^ (Nsched 0)` on `S`; every later
step (`formal_stability_i_on`, the tracking induction, `floor_stability`,
`inversion_stability`) consults only the fixed series `L` up to the budget.  So the
only change is substituting `hgu ((Nsched 0 : ℤ) - 1) hK` for `hgov ((Nsched 0 : ℤ) - 1)`;
no raise of `K` is required. -/
theorem formal_stability_i_governs_on_finite (S : Set ℕ) (a : ℕ → ℝ) (L : ℚ⸨X⸩)
    (K : ℤ) (D : ℕ) (M Nsched : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hK : (Nsched 0 : ℤ) - 1 ≤ K) (hgu : GovernsUpToOn K S L a)
    (hbud : ∀ m ≤ D, 2 * M m < Nsched m)
    (hsched : ∀ m, m < D → Nsched (m + 1) + 2 * M m ≤ Nsched m)
    (hnondeg : ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      c / (n : ℝ) ^ M m ≤ Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ∧
        Int.fract (realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)) ≤ 1 - c / (n : ℝ) ^ M m) :
    ∀ m ≤ D, ∀ᶠ n : ℕ in atTop, n ∈ S →
      realPQ m (a n) = (⌊realGaussIter m (pval L ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ᶠ n in atTop, n ∈ S →
      |a n - pval L ((Nsched 0 : ℤ) - 1) n| ≤ C₀ / (n : ℝ) ^ Nsched 0 := by
    convert hgu ((Nsched 0 : ℤ) - 1) hK using 1
    unfold BigOpowOn; aesop
  have hC₂ : ∀ᶠ n : ℕ in atTop, n ∈ S →
      |a n - pval L (↑(Nsched 0) - 1) n| ≤ max C₀ 0 / (n : ℝ) ^ Nsched 0 := by
    filter_upwards [hC₀] with n hn hn' using le_trans (hn hn') (by gcongr; norm_num)
  have := formal_stability_i_on (l := atTop ⊓ 𝓟 S) (inf_le_left) a
    (fun n => pval L (↑(Nsched 0) - 1) n) D M Nsched c (max C₀ 0) hc (le_max_right _ _)
    hbud hsched ?_ ?_ <;> simp_all +decide [Filter.eventually_inf_principal]

/-! ## GovC ⟹ on-class finite-order governance by a fixed local series -/

/-- If `(a_n)` is governed by a continuous family `F` and a fixed series `L₀` agrees
with `F(ofNat n)` to order `K` for every `n` in a class `S`, then `(a_n)` is governed
by `L₀` to order `K` on `S`.  (Generalizes `per_class_governsUpTo_on` to an arbitrary
fixed series agreeing with `F` on the class.) -/
theorem govUpToOn_of_govC_agree (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (K : ℤ) (S : Set ℕ) (L₀ : ℚ⸨X⸩)
    (hagree : ∀ n ∈ S, ∀ k : ℤ, k ≤ K → (F (ZHat.ofNat n)).coeff k = L₀.coeff k) :
    GovernsUpToOn K S L₀ a := by
  intro N hNK
  obtain ⟨C, hC⟩ := hgov N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn hnS
  have hpv : pval (F (ZHat.ofNat n)) N n = pval L₀ N n := by
    rw [pval_congr]
    intro k hk
    exact hagree n hnS k (le_trans hk hNK)
  rw [← hpv]; exact hn

/-! ## Theorem 4.1 — case A: irrational clopen ⟹ quasi-polynomial `realPQ` -/

/-- **Theorem 4.1 (case A, on a class).**
Let `F : C(Ẑ, ℚ⸨X⸩)` be a continuous governing family with `GovC F a`, and let `r` be a
residue at which the local value `F(ofNat r)` is *irrational*.  Then there is an aligned
residue class `{n | n % D⋆ = r⋆}` (a common refinement of the local-constancy modulus and
the branch tower `allResBranch (F(ofNat r)) r`) on which, for every depth `m ≤ J`, the
depth-`m` real partial quotient `realPQ m (a n)` is eventually **exactly** the evaluation
of a genuine `ℚ[X]` polynomial `bfloorPoly (β.tower m) (β.Ds m) (β.b m)` at `n`; that
polynomial is **integer-valued** on the class (so `n ↦ realPQ m (a n)` is a
quasi-polynomial there); and the branch degrees grow without bound (condition (C)).

The evaluation point `n` is kept throughout (no reindexing): the class facts are moved
from the coarser local-constancy class to the finer aligned class by `BigOpowOn`
restriction (`GovernsUpToOn.subset`).  The one new analytic input is
`formal_stability_i_governs_on_finite` (Lemma 2.2). -/
theorem realPQ_quasiPoly_caseA_onClass
    (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (r : ℕ) (hirr : ¬ IsRat (F (ZHat.ofNat r))) (J : ℕ) :
    ∃ (Dstar rstar : ℕ), 0 < Dstar ∧ rstar < Dstar ∧
      (∀ m ≤ J, ∀ᶠ n : ℕ in atTop, n % Dstar = rstar →
          realPQ m (a n)
            = (((bfloorPoly ((allResBranch (F (ZHat.ofNat r)) r).tower m)
                  ((allResBranch (F (ZHat.ofNat r)) r).Ds m)
                  ((allResBranch (F (ZHat.ofNat r)) r).b m)).eval (n : ℚ) : ℚ) : ℝ)) ∧
      (∀ m ≤ J, ∀ n : ℕ, 1 ≤ n → n % Dstar = rstar →
          ∃ z : ℤ, (bfloorPoly ((allResBranch (F (ZHat.ofNat r)) r).tower m)
                  ((allResBranch (F (ZHat.ofNat r)) r).Ds m)
                  ((allResBranch (F (ZHat.ofNat r)) r).b m)).eval (n : ℚ) = (z : ℚ)) ∧
      (∀ B : ℕ, ∃ Mdeg : ℕ, B ≤ ∑ j ∈ Finset.range (Mdeg + 1),
          (bfloorPoly ((allResBranch (F (ZHat.ofNat r)) r).tower j)
                  ((allResBranch (F (ZHat.ofNat r)) r).Ds j)
                  ((allResBranch (F (ZHat.ofNat r)) r).b j)).natDegree) := by
  set L₀ := F (ZHat.ofNat r) with hL₀
  set β := allResBranch L₀ r with hβ
  obtain ⟨M, c, K₀, hc, hnd⟩ := β.branch_nondeg hirr J
  obtain ⟨K₇, htrack⟩ := β.branch_tracking hirr J
  set Kbound := max K₀ K₇ with hKbound
  set Nsched : ℕ → ℕ := fun m => (∑ i ∈ Finset.Icc m J, 2 * M i) + Kbound + 1 with hNs
  have hNs0_ge : Kbound + 1 ≤ Nsched 0 := by simp only [hNs]; omega
  have hNs0_pos : 1 ≤ Nsched 0 := by omega
  have hK₀le' : K₀ ≤ Kbound := le_max_left _ _
  have hK₇le' : K₇ ≤ Kbound := le_max_right _ _
  have hbud : ∀ m ≤ J, 2 * M m < Nsched m := by
    intro m hm
    have hle : 2 * M m ≤ ∑ i ∈ Finset.Icc m J, 2 * M i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (2 * M i)) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    simp only [hNs]; omega
  have hsched : ∀ m, m < J → Nsched (m + 1) + 2 * M m ≤ Nsched m := by
    intro m hm
    have hsplit : ∑ i ∈ Finset.Icc m J, 2 * M i
        = (∑ i ∈ Finset.Icc (m + 1) J, 2 * M i) + 2 * M m := by
      have hunion : Finset.Icc m J = insert m (Finset.Icc (m + 1) J) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    simp only [hNs]; omega
  -- local constancy at order `Nsched 0 - 1`
  obtain ⟨D₀, hD₀, L, -, hlc⟩ := finite_order_local_constancy F ((Nsched 0 : ℤ) - 1)
  have hDsJpos : 0 < β.Ds J := β.hDpos J
  have hDstar_pos : 0 < Nat.lcm D₀ (β.Ds J) := by
    have : 0 < D₀ := hD₀; positivity
  -- the two class inclusions of the alignment (Lemma 3.1)
  have hsub_D₀ : {n : ℕ | n % Nat.lcm D₀ (β.Ds J) = r % Nat.lcm D₀ (β.Ds J)}
      ⊆ {n : ℕ | n % D₀ = r % D₀} := by
    intro n hn
    exact Nat.ModEq.of_dvd (Nat.dvd_lcm_left D₀ (β.Ds J)) hn
  have hbJ : β.b J ≡ r [MOD β.Ds J] := by
    rw [hβ, allResBranch_b]; exact Nat.mod_modEq r _
  have hsub_br : {n : ℕ | n % Nat.lcm D₀ (β.Ds J) = r % Nat.lcm D₀ (β.Ds J)}
      ⊆ {n : ℕ | n ≡ β.b J [MOD β.Ds J]} := by
    intro n hn
    have h1 : n ≡ r [MOD β.Ds J] := Nat.ModEq.of_dvd (Nat.dvd_lcm_right D₀ (β.Ds J)) hn
    exact h1.trans hbJ.symm
  -- on-class finite-order governance by the fixed local series `L₀`
  have hag : ∀ n ∈ {n : ℕ | n % D₀ = r % D₀}, ∀ k : ℤ, k ≤ (Nsched 0 : ℤ) - 1 →
      (F (ZHat.ofNat n)).coeff k = L₀.coeff k := by
    intro n hn k hk
    have hn' : n % D₀ = r % D₀ := hn
    rw [hlc n k hk, hn', ← hlc r k hk, hL₀]
  have hgu : GovernsUpToOn ((Nsched 0 : ℤ) - 1)
      {n : ℕ | n % Nat.lcm D₀ (β.Ds J) = r % Nat.lcm D₀ (β.Ds J)} L₀ a :=
    (govUpToOn_of_govC_agree F a hgov ((Nsched 0 : ℤ) - 1) _ L₀ hag).subset hsub_D₀
  -- Lemma 2.2 on the aligned class
  have hstab : ∀ m ≤ J, ∀ᶠ n : ℕ in atTop,
      n ∈ {n : ℕ | n % Nat.lcm D₀ (β.Ds J) = r % Nat.lcm D₀ (β.Ds J)} →
      realPQ m (a n) = (⌊realGaussIter m (pval L₀ ((Nsched 0 : ℤ) - 1) n)⌋ : ℝ) := by
    refine formal_stability_i_governs_on_finite _ a L₀ ((Nsched 0 : ℤ) - 1) J M Nsched c hc
      le_rfl hgu hbud hsched ?_
    intro m hm
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₀le : K₀ ≤ Nsched 0 - 1 := by omega
    filter_upwards [hnd (Nsched 0 - 1) hK₀le m hm] with n hn hnS
    rw [← hcast]
    exact hn (hsub_br hnS)
  -- assemble the three clauses
  refine ⟨Nat.lcm D₀ (β.Ds J), r % Nat.lcm D₀ (β.Ds J), hDstar_pos,
    Nat.mod_lt _ hDstar_pos, ?_, ?_, ?_⟩
  · intro m hm
    have hcast : ((Nsched 0 - 1 : ℕ) : ℤ) = (Nsched 0 : ℤ) - 1 := by omega
    have hK₇le : K₇ ≤ Nsched 0 - 1 := by omega
    filter_upwards [hstab m hm, htrack (Nsched 0 - 1) hK₇le m hm] with n hn hn' hnS
    rw [hn hnS, ← bfloorVal_eq_bfloorPoly_eval, ← hcast]
    exact hn' (hsub_br hnS)
  · intro m hm n hn1 hnS
    have hclass : n ≡ β.b m [MOD β.Ds m] := β.class_subset hm (hsub_br hnS)
    obtain ⟨z, hz⟩ := bfloorVal_intVal (β.hper m) (β.b m) hn1 hclass
    exact ⟨z, by rw [← bfloorVal_eq_bfloorPoly_eval]; exact_mod_cast hz⟩
  · exact fun B => branch_degree_growth hirr β B

end QPCF
