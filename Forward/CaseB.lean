import Forward.CaseA

/-!
# Case B of the general-family forward: super-polynomial (rational / terminating) branches

This file formalizes **case B** of `forward_caseB.tex`.  On a residue class where the
governing family's local value `L` is *rational*, `L`'s **formal** continued fraction
terminates at a depth `M` (`terminates_iff_isRat_uncond`), but the governed real sequence
`(a n)` is only *asymptotic* to the rational value `P/Q` and is generically irrational, so
its (real) continued fraction does **not** terminate: past depth `M` the real partial
quotients grow *super-polynomially* (the `M`-th complete quotient sits `o(n^{-k})`-close
to an integer for every `k`).  This super-polynomial growth is the honest Definition-3.2
case (B); it is **not** exact termination.

## Contents

* **Definition 3.1** `CaseB a D r M` — the terminating (super-polynomial) branch predicate,
  clauses (B1) [case-A conclusion up to depth `M`] and (B2) [super-polynomial growth of
  `realPQ (M+1)` on the class].
* **Definition 3.2** `CorrectedDef32AB a` — the case-A (`CorrectedDef32`) ∨ case-B space.
* **Lemma 3.1** `caseB_fract_decay` — super-polynomial fractional decay of the `M`-th real
  complete quotient (the one genuinely new analytic input; reuses the branch tracking
  transport `real_tracks_formal`).
* **Lemma 3.2** `caseB_superpoly` — hence `realPQ (M+1)` grows super-polynomially.
* **Proposition 4.1** `caseB_forward` — rational clopen ⟹ case B.
* **Proposition 5.1** `caseB_converse` — case B ⟹ governed by the rational convergent.

The same `CaseB` predicate serves both Propositions 4.1 and 5.1.
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-! ## Definition 3.1 — the terminating (super-polynomial) branch predicate -/

/-- **Definition 3.1 (terminating / super-polynomial branch).**
For a sequence `a`, a modulus/residue `(D, r)` and a depth `M`, `CaseB a D r M` holds if:

* **(B1)** for each `m ≤ M`, `n ↦ realPQ m (a n)` is eventually an integer-valued
  quasi-polynomial on the class `{n | n % D = r}` (the case-A conclusion up to depth `M`);
  and
* **(B2)** `realPQ (M+1)` grows super-polynomially on the class: for every `k`, eventually
  `(n : ℝ)^k ≤ realPQ (M+1) (a n)` on the class. -/
def CaseB (a : ℕ → ℝ) (D r M : ℕ) : Prop :=
  (∀ m ≤ M, ∃ P : Polynomial ℚ,
      (∀ n : ℕ, ∃ z : ℤ, P.eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
      (∀ᶠ n : ℕ in atTop, n % D = r →
        realPQ m (a n) = (((P.eval ((n : ℕ) : ℚ)) : ℚ) : ℝ))) ∧
  (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n % D = r → (n : ℝ) ^ k ≤ realPQ (M + 1) (a n))

/-! ## Definition 2.1 — the terminating branch predicate, and the corrected case B -/

/-- **Definition 2.1 (terminating branch).**
`TerminatesAt a D r M` holds if:

* **(B1)** for each `m ≤ M`, `n ↦ realPQ m (a n)` is eventually an integer-valued
  quasi-polynomial on the class `{n | n % D = r}` (the *same* (B1) clause as `CaseB`);
  and
* **(T)** the `M`-th real complete quotient has eventually vanishing fractional part on
  the class: `∀ᶠ n, n % D = r → Int.fract (realGaussIter M (a n)) = 0`.

By the fundamental continued-fraction identity, (T) gives `a n = P_M(n)/Q_M(n)` exactly on
the class, with `P_M, Q_M` the (B1) continuants; this is the terminating / rational branch
missed by the super-polynomial `CaseB`.  (The constant `a = 1` satisfies
`TerminatesAt 1 1 0 0`: `realPQ 0 1 = 1` is constant and `Int.fract (realGaussIter 0 1) =
Int.fract 1 = 0`.) -/
def TerminatesAt (a : ℕ → ℝ) (D r M : ℕ) : Prop :=
  (∀ m ≤ M, ∃ P : Polynomial ℚ,
      (∀ n : ℕ, ∃ z : ℤ, P.eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
      (∀ᶠ n : ℕ in atTop, n % D = r →
        realPQ m (a n) = (((P.eval ((n : ℕ) : ℚ)) : ℚ) : ℝ))) ∧
  (∀ᶠ n : ℕ in atTop, n % D = r → Int.fract (realGaussIter M (a n)) = 0)

/-- **Corrected case-B predicate (`CaseB'`).**  Definition-3.2 case B is *terminating or
super-polynomial*: on the class `{n | n % D = r}`, `a` either terminates at depth `M`
(`TerminatesAt`, the rational branch — rational constants, `0`, terminating convergents)
or grows super-polynomially past depth `M` (`CaseB`, the asymptotically-irrational
branch).  Remark 1.1 shows there is no third case among governed rational branches.  The
*identical* `CaseB'` predicate is used in `S_CF` (`CorrectedDef32AB`), the forward
(`caseB'_forward`), and the converse (`caseB'_converse`). -/
def CaseB' (a : ℕ → ℝ) (D r M : ℕ) : Prop :=
  TerminatesAt a D r M ∨ CaseB a D r M

/-! ## Definition 2.1 / Definition 3.2 — the per-thread case-A ∨ case-B space -/

/- ⚠  SUPERSEDED (final assembly, `forward_assembly.tex` §1).  The original coarse form

    `CorrectedDef32AB a := Nonempty (CorrectedDef32 a) ∨ (∃ D r M, 0 < D ∧ r < D ∧ CaseB a D r M)`

is *false-permitting for the converse*: a sequence with one case-B class and arbitrary
(ungoverned) behaviour on another class satisfies the second disjunct, yet is not
governed, so `S_CF ⊆ govGenSubring` would fail.  It is replaced below by the genuine
**per-thread dichotomy** (Definition 2.1): a single modulus datum `p` on the factorial
tower `D_m = m!` such that *every* coherent residue thread `t` is either case A or case B.
The coarse form is preserved here, commented out, for the record. -/

/-- **Case-A content along a single coherent residue thread `t`** (the `TowerH1 ∧ TowerH2`
/ `CorrectedDef32` case-(A)+(C) content of Definition 3.2, restricted to the classes
`{n | (n : ZMod (m!)) = t m}` that the thread `t` determines on the factorial tower
`D_m = m!`): exact per-class quasi-polynomial partial quotients (hA), integrality (hInt),
positivity (hpos), and the degree-growth condition (C) (hC). -/
def CFThreadCaseA (a : ℕ → ℝ) (p : ∀ m, ZMod (Nat.factorial m) → Polynomial ℚ)
    (t : ∀ m, ZMod (Nat.factorial m)) : Prop :=
  (∀ m, ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (Nat.factorial m)) = t m →
      realPQ m (a n) = (((p m (t m)).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) ∧
  (∀ m (n : ℕ), 1 ≤ n → ((n : ℕ) : ZMod (Nat.factorial m)) = t m →
      ∃ z : ℤ, (p m (t m)).eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
  (∀ m, 1 ≤ m → ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (Nat.factorial m)) = t m →
      0 < (p m (t m)).eval ((n : ℕ) : ℚ)) ∧
  (∀ B : ℕ, ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M + 1), (p j (t j)).natDegree)

/-- **Definition 1.1 (Membership case B, `forward_membership_assembly.tex` §1).**
`CaseBmem a D r` holds when the residue class `{n | n % D = r}` is governed by a
*rational* Laurent series `g`.  This is exactly the conclusion of `caseB'_converse`, so it
makes the case-B *forward* immediate (Proposition 2.2) and the case-B *converse* trivial
(the witness `g` is handed back).  It sidesteps the rational-branch `(B1)` non-degeneracy
obstruction that the partial-quotient forms `TerminatesAt`/`CaseB` require. -/
def CaseBmem (a : ℕ → ℝ) (D r : ℕ) : Prop :=
  ∃ g : ℚ⸨X⸩, IsRat g ∧ GovernsOn {n : ℕ | n % D = r} g a

/-- **Definition 2.1 / Definition 3.2 (corrected — the per-thread dichotomy,
membership case B).**  `CorrectedDef32AB a` holds if there is a single modulus datum `p`
(per-residue-class polynomials on the factorial tower `D_m = m!`) such that for *every*
coherent residue thread `t` (a point of `Ẑ`, i.e. `transZMF m (t (m+1)) = t m` for all
`m`), on the classes `t` determines the sequence is eventually either

* **case A** — `CFThreadCaseA a p t` (asymptotically polynomial partial quotients at all
  depths with condition (C) — the `CorrectedDef32` content on that thread), or
* **case B** — `∃ M, CaseBmem a (M!) (t M).val` (the class is governed by a rational
  series — Definition 1.1).

`S_CF := {a | CorrectedDef32AB a}`.  Membership case B is exactly what `caseB'_converse`
outputs, so the two per-clopen directions compose: the forward's case-B arm is immediate
(Proposition 2.2) and the converse hands back the rational governing witness.

(⚠  SUPERSEDED, `forward_membership_assembly.tex` §1.  The previous case-B disjunct was the
partial-quotient form `∃ M, CaseB' a (M!) (t M).val M`.  It is replaced by the membership
form `∃ M, CaseBmem a (M!) (t M).val` because the partial-quotient forward on rational
threads is gated on non-degeneracy theory absent from the project; membership removes that
obstruction.  The equivalence `CaseBmem ↔ (TerminatesAt ∨ CaseB)` can be recorded
separately as the partial-quotient characterization.) -/
def CorrectedDef32AB (a : ℕ → ℝ) : Prop :=
  ∃ p : ∀ m, ZMod (Nat.factorial m) → Polynomial ℚ,
    ∀ (t : ∀ m, ZMod (Nat.factorial m)),
      (∀ m, transZMF m (t (m + 1)) = t m) →
      CFThreadCaseA a p t ∨ (∃ M : ℕ, CaseBmem a (Nat.factorial M) ((t M).val))

/-- **`S_CF`** — the corrected continued-fraction space `{a | CorrectedDef32AB a}`
(Definition 3.2, with case B = terminating ∨ super-polynomial). -/
def S_CF : Set (ℕ → ℝ) := {a | CorrectedDef32AB a}

/-- **Off-class extension of an on-class governance bound.**  From an on-class `O(n^{-(K+1)})`
comparison of `a` to `pval L K`, produce a global sequence `ã` agreeing with `a` on the class
and satisfying the *unconditional* base bound `|ã n - pval L K n| ≤ C₀/n^{K+1}` — the shape
consumed by `real_tracks_formal`.  (Off the class, `ã` is defined to be `pval L K`, so the
error there is `0`.) -/
theorem exists_base_of_governsOn (S : Set ℕ) (a : ℕ → ℝ) (L : ℚ⸨X⸩) (Knat : ℕ)
    (h : BigOpowOn S (fun n => a n - pval L (Knat : ℤ) n) (-((Knat : ℤ) + 1))) :
    ∃ (atil : ℕ → ℝ) (C0 : ℝ), 0 ≤ C0 ∧ (∀ n ∈ S, atil n = a n) ∧
      ∀ᶠ n : ℕ in atTop, |atil n - pval L (Knat : ℤ) n| ≤ C0 / (n : ℝ) ^ (Knat + 1) := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n => if n ∈ S then a n else pval L (Knat : ℤ) n, max C 0, le_max_right _ _,
    fun n hn => by simp [hn], ?_⟩
  filter_upwards [hC, Filter.eventually_gt_atTop 0] with n hn hnpos
  by_cases hnS : n ∈ S
  · simp only [hnS, if_true]
    have hb := hn hnS
    have hcast : (n : ℝ) ^ (-((Knat : ℤ) + 1)) = ((n : ℝ) ^ (Knat + 1))⁻¹ := by
      rw [← zpow_natCast (n : ℝ) (Knat + 1)]; push_cast; rw [zpow_neg]
    rw [hcast] at hb
    rw [div_eq_mul_inv]
    exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · simp only [hnS, if_false, sub_self, abs_zero]
    positivity

/-! ## Lemma 3.1 — super-polynomial fractional decay of the `M`-th complete quotient -/

/-
**Lemma 3.1 (super-polynomial fractional decay).**
Fix a class `S` and a rational `L` with `GovernsOn S L a`, whose formal continued
fraction terminates at depth `M` (`fFract L M = 0`, non-degenerate below `M`).  On `S`,
the fractional part of the `M`-th real complete quotient decays faster than every
polynomial: for every `k`, `n ↦ Int.fract (realGaussIter M (a n)) = O(n^{-k})` along `S`.

The proof transports the `O(n^{-N-1})` governance error through the `M` real Gauss steps
via `real_tracks_formal` (reusing the `inversion_stability`/`floor_stability` bookkeeping),
using non-degeneracy only *below* `M`.  As governance holds to every order (`GovC` supplies
all orders), the tracked error at depth `M` beats every polynomial.

`hfloorM` is the depth-`M` floor identity (the case-A conclusion at `m = M`): it records
that the `M`-th real partial quotient is eventually the integer formal floor value, which
pins `realGaussIter M (a n)` just *above* that integer (the genuine non-degeneracy /
genericity input singled out in Remark 2.1).
-/
theorem caseB_fract_decay
    (a : ℕ → ℝ) (L : ℚ⸨X⸩) (S : Set ℕ) (M : ℕ)
    (hgov : GovernsOn S L a)
    (hterm : fFract L M = 0)
    (hnd : ∀ m < M, fFract L m ≠ 0)
    (hs : ∀ m < M, ∃ sm : ℕ, 1 ≤ sm ∧ (fFract L m).order = (sm : ℤ))
    (hint : ∀ m ≤ M, ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ m < M, ∃ (c : ℝ) (Md : ℕ), 0 < c ∧ ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ Md ≤ pval (fFract L m) K n ∧
          pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ Md)
    (hfloorM : ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop, n ∈ S →
        (⌊realGaussIter M (a n)⌋ : ℝ) = pval (fFloor L M) K n) :
    ∀ k : ℕ, BigOpowOn S (fun n => Int.fract (realGaussIter M (a n))) (-(k : ℤ)) := by
  intro k;
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ m < M, ∃ Md : ℕ, ∀ K : ℤ, ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ^ Md ≤ pval (fFract L m) K n ∧ pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ Md := by
    choose! c Md hc using hnondeg;
    by_cases hM : M = 0;
    · exact ⟨ 1, by norm_num, by aesop ⟩;
    · obtain ⟨m₀, hm₀⟩ : ∃ m₀ ∈ Finset.range M, ∀ m ∈ Finset.range M, c m₀ ≤ c m := by
        exact Finset.exists_min_image _ _ ⟨ _, Finset.mem_range.mpr ( Nat.pos_of_ne_zero hM ) ⟩;
      use c m₀;
      simp +zetaDelta at *;
      exact ⟨ hc m₀ hm₀.1 |>.1, fun m hm => ⟨ Md m, fun K => by obtain ⟨ a, ha ⟩ := hc m hm |>.2 K; exact ⟨ a, fun n hn => ⟨ by exact le_trans ( by gcongr ; exact hm₀.2 m hm ) ( ha n hn |>.1 ), by exact le_trans ( ha n hn |>.2 ) ( by gcongr ; exact hm₀.2 m hm ) ⟩ ⟩ ⟩ ⟩;
  choose! Md hMd using hc.2;
  obtain ⟨sf, hsf1, hsford⟩ : ∃ sf : ℕ → ℕ, (∀ m < M, 1 ≤ sf m) ∧ (∀ m < M, (fFract L m).order = sf m) := by
    choose! sf hsf1 hsf2 using hs; exact ⟨ sf, hsf1, hsf2 ⟩ ;
  -- Set schedule parameters:
  set q : ℕ → ℕ := fun m => (k + 1 + 2 * (Finset.sup (Finset.range (M + 1)) (fun m => Md m))) + ∑ i ∈ Finset.Ico m M, (2 * Md i + sf i + 1)
  set Knat : ℕ := q 0 - 1
  have hKn1 : Knat + 1 = q 0 := by
    exact Nat.succ_pred_eq_of_pos ( Nat.pos_of_ne_zero ( by aesop ) );
  -- Choose base error:
  obtain ⟨atil, C0, hC0nn, hatil_eq, hbase⟩ := exists_base_of_governsOn S a L Knat (hgov (Knat:ℤ));
  obtain ⟨C, hCnn, hCev⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |realGaussIter M (atil n) - pval (gaussIter M L) Knat n| ≤ C / (n : ℝ) ^ q M := by
    apply real_tracks_formal L atil M Knat (fun m => Md m) sf q c C0 hc.left hC0nn;
    any_goals tauto;
    · grind;
    · intro m hm; rw [ Nat.le_sub_iff_add_le ] <;> norm_num [ q ] ;
      · exact lt_add_of_pos_of_le ( by positivity ) ( Finset.single_le_sum ( fun i _ => by positivity ) ( Finset.mem_range.mpr hm ) |> le_trans ( by linarith [ hsf1 m hm ] ) );
      · exact le_add_of_le_of_nonneg ( by linarith ) ( Nat.zero_le _ );
    · intro m hm; simp +zetaDelta at *;
      exact lt_add_of_lt_of_nonneg ( by linarith [ show Md m ≤ Finset.sup ( Finset.range ( M + 1 ) ) ( fun m => Md m ) from Finset.le_sup ( f := fun m => Md m ) ( Finset.mem_range.mpr ( by linarith ) ) ] ) ( Nat.zero_le _ );
    · intro m hm; simp +decide [ q, Finset.sum_Ico_eq_sum_range ] ;
      rw [ show M - m = ( M - ( m + 1 ) ) + 1 by omega, Finset.sum_range_succ' ] ; simp +arith +decide [ Finset.sum_range_succ ];
    · intro m hm; rw [ hKn1 ] ; simp +arith +decide [ q ] ;
      rw [ ← Finset.sum_range_add_sum_Ico _ ( by linarith : m + 1 ≤ M ) ];
      simp +arith +decide [ Finset.sum_range_succ ];
  refine' ⟨ C, _ ⟩;
  filter_upwards [ hCev, hfloorM Knat, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'';
  intro hnS
  have h_at : realGaussIter M (atil n) = realGaussIter M (a n) := by
    rw [hatil_eq n hnS]
  have h_g : pval (gaussIter M L) Knat n = pval (fFloor L M) Knat n := by
    rw [ gaussIter_split, hterm, add_zero ]
  rw [h_at, h_g] at hn
  have hfr : Int.fract (realGaussIter M (a n)) = realGaussIter M (a n) - pval (fFloor L M) Knat n := by
    rw [ ← hn' hnS, Int.fract ]
  rw [hfr]
  refine le_trans hn ?_;
  rw [ div_eq_mul_inv, ← zpow_natCast, ← zpow_neg ];
  exact mul_le_mul_of_nonneg_left ( zpow_le_zpow_right₀ ( mod_cast hn'' ) ( by linarith [ show q M ≥ k from by exact le_add_of_le_of_nonneg ( by linarith ) ( Nat.zero_le _ ) ] ) ) hCnn

/-! ## Lemma 3.2 — super-polynomial growth of `realPQ (M+1)` -/

/-
**Lemma 3.2 (super-polynomial partial quotient).**
Under Lemma 3.1's decay of the `M`-th fractional part (`hdecay`) and its eventual
non-vanishing on the class (`hpos`), the `(M+1)`-st real partial quotient grows
super-polynomially on `S`: `∀ k, ∀ᶠ n, n ∈ S → (n : ℝ)^k ≤ realPQ (M+1) (x n)`.

`realPQ (M+1) (x n) = ⌊1 / Int.fract (realGaussIter M (x n))⌋`; by `hdecay` the
denominator is `o(n^{-(k+1)})`, so the reciprocal (hence its floor) exceeds `n^k`.
-/
theorem caseB_superpoly
    (x : ℕ → ℝ) (S : Set ℕ) (M : ℕ)
    (hdecay : ∀ k : ℕ, BigOpowOn S (fun n => Int.fract (realGaussIter M (x n))) (-(k : ℤ)))
    (hpos : ∀ᶠ n : ℕ in atTop, n ∈ S → 0 < Int.fract (realGaussIter M (x n))) :
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ S → (n : ℝ) ^ k ≤ realPQ (M + 1) (x n) := by
  intro k;
  -- By definition of `realPQ`, we have `realPQ (M + 1) (x n) = (⌊realGaussIter (M + 1) (x n)⌋ : ℝ)`.
  have h_realPQ_def : ∀ n, realPQ (M + 1) (x n) = ⌊(Int.fract (realGaussIter M (x n)))⁻¹⌋ := by
    intro n
    simp [realPQ, realGaussIter_succ_fract]
  generalize_proofs at *; (
  -- By definition of `BigOpowOn`, we know that for any `k`, there exists `C` such that `|Int.fract (realGaussIter M (x n))| ≤ C * (n : ℝ) ^ (-k : ℤ)` for sufficiently large `n`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |Int.fract (realGaussIter M (x n))| ≤ C * (n : ℝ) ^ (-(k + 1) : ℤ) := by
    convert hdecay ( k + 1 ) using 1
  generalize_proofs at *; (
  filter_upwards [ hC, hpos, Filter.eventually_ge_atTop ⌈C⌉₊, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'' hn''' ; simp_all +decide [ abs_of_pos ] ; (
  intro hnS
  have h_inv : (Int.fract (realGaussIter M (x n)))⁻¹ ≥ (n : ℝ) ^ k := by
    have h_inv : (Int.fract (realGaussIter M (x n))) ≤ (n : ℝ) ^ (-(k + 1) : ℤ) * n := by
      convert hn hnS |> le_trans <| mul_le_mul_of_nonneg_right hn'' <| by positivity using 1 ; ring
    generalize_proofs at *; (
    refine' le_trans _ ( inv_anti₀ ( hn' hnS ) h_inv ) ; norm_cast ; norm_num [ pow_succ, mul_assoc, ne_of_gt ( zero_lt_one.trans_le hn''' ) ] ; ring_nf ;
    rw [ mul_right_comm, mul_inv_cancel₀ ( by positivity ), one_mul ])
  generalize_proofs at *; (
  exact_mod_cast Int.le_floor.mpr ( mod_cast h_inv )))))

/-! ## Converse helper lemmas -/

/-
The expansion-at-infinity of a polynomial is a rational series.
-/
theorem isRat_polyExpansion (P : Polynomial ℚ) : IsRat (polyExpansion P) := by
  have h_sum : ∀ (s : Finset ℕ), IsRat (∑ i ∈ s, HahnSeries.single (-(i : ℤ)) (P.coeff i)) := by
    intro s
    induction' s using Finset.induction with i s hi ih;
    · exact QPCF.isRat_zero;
    · convert IsRat.add _ _ using 1;
      convert Finset.sum_insert hi;
      · exact isRat_single _ _;
      · exact ih;
  convert h_sum ( Finset.range ( P.natDegree + 1 ) ) using 1

/-
If the next real complete quotient is nonzero, so is the current one.
-/
theorem realGaussIter_ne_zero_of_succ (x : ℝ) (j : ℕ)
    (h : realGaussIter (j + 1) x ≠ 0) : realGaussIter j x ≠ 0 := by
  contrapose! h;
  convert realGaussIter_succ_fract j x using 1 ; aesop

/-
A positive-depth real partial quotient is at least `1`, given the next complete
quotient is nonzero (so the previous fractional part is genuinely in `(0,1)`).
-/
theorem one_le_realPQ_of_succ_ne_zero (x : ℝ) (j : ℕ)
    (h : realGaussIter (j + 1) x ≠ 0) : (1 : ℝ) ≤ realPQ (j + 1) x := by
  contrapose! h;
  unfold realPQ at h; norm_num at h;
  rw [ realGaussIter_succ_fract ] at *;
  norm_cast at *;
  contrapose! h;
  exact Int.floor_pos.mpr ( by nlinarith [ inv_mul_cancel₀ ( show ( Int.fract ( realGaussIter j x ) ) ≠ 0 from by aesop ), Int.fract_nonneg ( realGaussIter j x ), Int.fract_lt_one ( realGaussIter j x ) ] )

/-
**Pure-arithmetic convergent error bound** (from `C1_real_convergent_error`).
If the tails are nonzero, the denominator continuant is `≥ 1` (and the previous one
`≥ 0`), and the `(M+1)`-st complete quotient is `≥ B > 0`, then `x` is within `1/B` of
its `M`-th convergent.
-/
theorem realConvergent_error_le (x : ℝ) (M : ℕ) (B : ℝ)
    (hx : ∀ j ≤ M + 1, realGaussIter j x ≠ 0)
    (hQ1 : (1 : ℝ) ≤ contDen (fun j => realPQ j x) (M + 1))
    (hQ0 : (0 : ℝ) ≤ contDen (fun j => realPQ j x) M)
    (hB : B ≤ realGaussIter (M + 1) x) (hBpos : 0 < B) :
    |x - contNum (fun j => realPQ j x) (M + 1) / contDen (fun j => realPQ j x) (M + 1)|
      ≤ 1 / B := by
  by_cases h : contDen ( fun j => realPQ j x ) ( M + 1 ) = 0 <;> simp_all +decide [ div_eq_inv_mul ];
  · linarith;
  · convert C1_real_convergent_error x M ( fun j hj => hx j ( by linarith ) ) |> le_of_eq |> le_trans <| ?_ using 1;
    · ring;
    · rw [ abs_of_nonneg, inv_eq_one_div, div_le_div_iff₀ ] <;> nlinarith [ mul_le_mul_of_nonneg_left hB ( show 0 ≤ contDen ( fun j => realPQ j x ) ( M + 1 ) by linarith ), mul_le_mul_of_nonneg_left hQ1 ( show 0 ≤ contDen ( fun j => realPQ j x ) ( M + 1 ) by linarith ) ]

/-
**Governance from all-order rational approximation.**  If `a n = P(n)/Q(n) + o(n^{-k})`
on `S` for every `k` (with `Q ≠ 0`), then `a` is governed on `S` by a rational series.
-/
theorem governsOn_of_ratApprox (a : ℕ → ℝ) (S : Set ℕ) (P Q : Polynomial ℚ) (hQ : Q ≠ 0)
    (happrox : ∀ k : ℕ, BigOpowOn S
      (fun n => a n - ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
      (-(k : ℤ))) :
    ∃ g : ℚ⸨X⸩, IsRat g ∧ GovernsOn S g a := by
  by_contra! h';
  -- Let g := polyExpansion P * (polyExpansion Q)⁻¹.
  set g : ℚ⸨X⸩ := polyExpansion P * (polyExpansion Q)⁻¹;
  refine' h' g _ _;
  · exact IsRat.mul ( isRat_polyExpansion P ) ( IsRat.inv ( isRat_polyExpansion Q ) );
  · intro N
    have h_approx : BigOpowOn S (fun n => a n - ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ)) (-(N + 1)) := by
      by_cases hN : 0 ≤ N + 1;
      · convert happrox ( Int.toNat ( N + 1 ) ) using 1 ; norm_num [ Int.toNat_of_nonneg hN ];
      · exact BigOpowOn.mono ( happrox 0 ) ( by linarith );
    have h_governance : BigOpowOn S (fun n => ((P.eval (n : ℚ) : ℚ) : ℝ) / ((Q.eval (n : ℚ) : ℚ) : ℝ) - pval g N n) (-(N + 1)) := by
      convert ( ratSeq_governs_expansion P Q hQ ).toOn S N using 1;
    convert BigOpowOn.add h_approx h_governance using 2 ; ring

/-
Denominator continuant is `≥ 0`, and `≥ 1` one step further, when the positive-depth
partial quotients are all `≥ 1`.
-/
theorem contDen_facts (f : ℕ → ℝ) (N : ℕ) (hf : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ f j) :
    0 ≤ contDen f N ∧ 1 ≤ contDen f (N + 1) := by
  induction' N with N ih <;> simp_all +decide [ contDen ];
  exact ⟨ by linarith [ ih fun j hj₁ hj₂ => hf j hj₁ ( by linarith ) ], by nlinarith [ ih fun j hj₁ hj₂ => hf j hj₁ ( by linarith ), hf ( N + 1 ) ( by linarith ) ( by linarith ) ] ⟩

/-
All real complete quotients up to depth `N` are nonzero, given the `N`-th one is.
-/
theorem realGaussIter_ne_zero_of_le (x : ℝ) (j N : ℕ) (hjN : j ≤ N)
    (h : realGaussIter N x ≠ 0) : realGaussIter j x ≠ 0 := by
  induction' N with N ih generalizing j;
  · grind;
  · cases hjN <;> simp_all +decide [ realGaussIter_succ_fract ];
    exact ih _ ‹_› ( by contrapose! h; simp_all +decide [ Int.fract_eq_iff ] )

/-
Numerator continuant depends only on the entries strictly below the index.
-/
theorem contNum_congr_lt (f g : ℕ → ℝ) (k : ℕ) (h : ∀ j, j < k → f j = g j) :
    contNum f k = contNum g k := by
  -- We proceed by induction on $k$.
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ contNum_succ2 ];
  grind

/-
Denominator continuant depends only on the entries strictly below the index.
-/
theorem contDen_congr_lt (f g : ℕ → ℝ) (k : ℕ) (h : ∀ j, j < k → f j = g j) :
    contDen f k = contDen g k := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ contDen_succ2 ];
  rw [ ih _ ( by linarith ) fun j hj => h j ( by linarith ), ih _ ( by linarith ) fun j hj => h j ( by linarith ) ]

/-- **Case B ⟹ rational approximation to all orders.**  The `M`-th convergent `P/Q` of the
(B1) partial-quotient polynomials approximates `a` to every polynomial order on the class. -/
theorem caseB_ratApprox (a : ℕ → ℝ) (D r M : ℕ) (hD : 0 < D) (hr : r < D)
    (hcase : CaseB a D r M) :
    ∃ (P Q : Polynomial ℚ), Q ≠ 0 ∧
      ∀ k : ℕ, BigOpowOn {n : ℕ | n % D = r}
        (fun n => a n - ((P.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Q.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
        (-(k : ℤ)) := by
  obtain ⟨hB1, hB2⟩ := hcase;
  choose! P hP_int hP_eq using hB1;
  refine' ⟨ polyContNum ( fun m => if m ≤ M then P m else 0 ) ( M + 1 ), polyContDen ( fun m => if m ≤ M then P m else 0 ) ( M + 1 ), _, _ ⟩;
  · have hQ_nonzero : ∃ᶠ n in atTop, n % D = r ∧ 1 ≤ (polyContDen (fun m => if m ≤ M then P m else 0) (M + 1)).eval (n : ℚ) := by
      have hQ_nonzero : ∀ᶠ n in atTop, n % D = r → 1 ≤ (polyContDen (fun m => if m ≤ M then P m else 0) (M + 1)).eval (n : ℚ) := by
        have hQ_nonzero : ∀ᶠ n in atTop, n % D = r → 1 ≤ contDen (fun m => realPQ m (a n)) (M + 1) := by
          have h_contDen_pos : ∀ᶠ n in atTop, n % D = r → ∀ j ≤ M, 1 ≤ realPQ (j + 1) (a n) := by
            have h_contDen_pos : ∀ᶠ n in atTop, n % D = r → realGaussIter (M + 1) (a n) ≠ 0 := by
              filter_upwards [ hB2 0 ] with n hn hn' using ne_of_gt <| lt_of_lt_of_le zero_lt_one <| hn hn' |> le_trans ( by norm_num ) |> le_trans <| Int.floor_le _;
            filter_upwards [ h_contDen_pos ] with n hn hn' j hj using one_le_realPQ_of_succ_ne_zero _ _ ( realGaussIter_ne_zero_of_le _ _ _ ( by linarith ) ( hn hn' ) );
          filter_upwards [ h_contDen_pos ] with n hn hn' using contDen_facts _ _ ( fun j hj₁ hj₂ => hn hn' ( j - 1 ) ( Nat.sub_le_of_le_add <| by linarith ) |> fun h => by cases j <;> aesop ) |>.2;
        have hQ_eq : ∀ᶠ n in atTop, n % D = r → contDen (fun m => realPQ m (a n)) (M + 1) = (polyContDen (fun m => if m ≤ M then P m else 0) (M + 1)).eval (n : ℚ) := by
          have hQ_allEq : ∀ᶠ n in atTop, n % D = r → ∀ m ≤ M, realPQ m (a n) = (((P m).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
            rw [ Filter.eventually_atTop ] at *;
            choose! N hN using fun m hm => Filter.eventually_atTop.mp ( hP_eq m hm );
            exact ⟨ Finset.sup ( Finset.Iic M ) N, fun n hn hn' m hm => hN m hm n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Iic.mpr hm ) ) hn ) hn' ⟩;
          filter_upwards [ hQ_allEq ] with n hn hn';
          rw [ contDen_congr_lt (fun m => realPQ m (a n)) (fun m => (((( if m ≤ M then P m else 0 ) ).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (M + 1) (fun j hj => by have := hn hn' j (by omega); simp only [Nat.lt_succ_iff.mp hj, if_pos] at *; rw [this]), contDen_eval_eq ];
        filter_upwards [ ‹∀ᶠ n in atTop, n % D = r → 1 ≤ contDen ( fun m => realPQ m ( a n ) ) ( M + 1 ) ›, hQ_eq ] with n hn hn' using fun hn'' => by exact_mod_cast hn hn'' |> le_trans <| hn' hn'' |> le_of_eq;
      rw [ Filter.frequently_atTop ] at *;
      rw [ Filter.eventually_atTop ] at hQ_nonzero; rcases hQ_nonzero with ⟨ N, hN ⟩ ; exact fun n => ⟨ r + D * ( n + N + 1 ), by nlinarith, by norm_num [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr ], hN _ ( by nlinarith ) ( by norm_num [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr ] ) ⟩ ;
    contrapose! hQ_nonzero; aesop;
  · intro k
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % D = r → 1 ≤ n ∧ (∀ j ≤ M, realPQ j (a n) = (((P j).eval (n:ℚ):ℚ):ℝ)) ∧ (∀ j ≤ M+1, realGaussIter j (a n) ≠ 0) ∧ (∀ j, 1 ≤ j → j ≤ M → (1:ℝ) ≤ realPQ j (a n)) := by
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % D = r → 1 ≤ n ∧ (∀ j ≤ M, realPQ j (a n) = (((P j).eval (n:ℚ):ℚ):ℝ)) := by
        choose! N₀ hN₀ using fun m hm => Filter.eventually_atTop.mp ( hP_eq m hm );
        exact ⟨ Max.max ( N₀ 0 ) 1 + ∑ m ∈ Finset.range ( M + 1 ), N₀ m, fun n hn hn' => ⟨ by linarith [ le_max_left ( N₀ 0 ) 1, le_max_right ( N₀ 0 ) 1, Finset.sum_nonneg fun m ( hm : m ∈ Finset.range ( M + 1 ) ) => Nat.zero_le ( N₀ m ) ], fun j hj => hN₀ j hj n ( by linarith [ le_max_left ( N₀ 0 ) 1, le_max_right ( N₀ 0 ) 1, Finset.single_le_sum ( fun m _ => Nat.zero_le ( N₀ m ) ) ( Finset.mem_range.mpr ( Nat.lt_succ_of_le hj ) ) ] ) hn' ⟩ ⟩;
      obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, n % D = r → realGaussIter (M + 1) (a n) ≠ 0 := by
        have := hB2 0;
        simp +zetaDelta at *;
        obtain ⟨ N₁, hN₁ ⟩ := this; use N₁; intros n hn hn'; specialize hN₁ n hn hn'; contrapose! hN₁; simp_all +decide [ realPQ ] ;
      use Max.max N₀ N₁;
      intros n hn hn_mod
      refine ⟨hN₀ n (le_trans (le_max_left _ _) hn) hn_mod |>.1, hN₀ n (le_trans (le_max_left _ _) hn) hn_mod |>.2, fun j hj => realGaussIter_ne_zero_of_le (a n) j (M + 1) hj (hN₁ n (le_trans (le_max_right _ _) hn) hn_mod), fun j hj₁ hj₂ => ?_⟩;
      have hjne : realGaussIter (j - 1 + 1) (a n) ≠ 0 :=
        realGaussIter_ne_zero_of_le ( a n ) ( j - 1 + 1 ) ( M + 1 ) ( by omega ) ( hN₁ n ( le_trans ( le_max_right _ _ ) hn ) hn_mod );
      have := one_le_realPQ_of_succ_ne_zero (a n) (j - 1) hjne;
      rwa [ Nat.sub_add_cancel hj₁ ] at this;
    refine' ⟨ 1, _ ⟩;
    filter_upwards [ Filter.eventually_ge_atTop N₀, hB2 k ] with n hn hn' hn'';
    have := realConvergent_error_le ( a n ) M ( ( n : ℝ ) ^ k ) ?_ ?_ ?_ ?_ ?_ <;> simp_all +decide [ zpow_neg, zpow_natCast ];
    · convert this using 2;
      congr! 2;
      · rw [ contNum_congr_lt (fun m => realPQ m (a n)) (fun m => (((( if m ≤ M then P m else 0 ) ).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (M + 1) (fun j hj => by have := hN₀ n hn hn'' |>.2.1 j (by omega); simp only [Nat.lt_succ_iff.mp hj, if_pos] at *; rw [this]) ];
        rw [ contNum_eval_eq ];
      · rw [ contDen_congr_lt (fun m => realPQ m (a n)) (fun m => (((( if m ≤ M then P m else 0 ) ).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)) (M + 1) (fun j hj => by have := hN₀ n hn hn'' |>.2.1 j (by omega); simp only [Nat.lt_succ_iff.mp hj, if_pos] at *; rw [this]) ];
        rw [ contDen_eval_eq ];
    · exact contDen_facts _ _ ( fun j hj₁ hj₂ => hN₀ n hn hn'' |>.2.2.2 j hj₁ hj₂ ) |>.2;
    · exact contDen_facts _ _ ( fun j hj₁ hj₂ => hN₀ n hn hn'' |>.2.2.2 j hj₁ hj₂ ) |>.1;
    · exact hn'.trans ( Int.floor_le _ );
    · exact pow_pos ( Nat.cast_pos.mpr ( hN₀ n hn hn'' |>.1 ) ) _

/-! ## Proposition 5.1 — case B converse: super-polynomial branch ⟹ governed by a rational -/

/-- **Proposition 5.1 (case B ⟹ governed by the rational convergent).**
If `CaseB a D r M` holds on the class `{n | n % D = r}`, then `a` is governed on that
class by a **rational** series `g` — the Laurent expansion of the `M`-th convergent `P/Q`
whose partial-quotient polynomials are exactly the (B1) quasi-polynomials.

Proof: (B1) gives the convergent continuants `P = polyContNum p (M+1)`,
`Q = polyContDen p (M+1)`; by (B2) the `(M+1)`-st complete quotient is super-polynomially
large, so the classical convergent error identity `C1_real_convergent_error` gives
`a n = P(n)/Q(n) + o(n^{-k})` for every `k` on the class.  `ratSeq_governs` governs the
rational sequence `n ↦ P(n)/Q(n)` by its expansion `g := polyExpansion P * (polyExpansion Q)⁻¹`
(which `IsRat`), and adding the `o(n^{-k})` correction preserves the `GovernsOn` bound. -/
theorem caseB_converse (a : ℕ → ℝ) (D r M : ℕ) (hD : 0 < D) (hr : r < D)
    (hcase : CaseB a D r M) :
    ∃ g : ℚ⸨X⸩, IsRat g ∧ GovernsOn {n : ℕ | n % D = r} g a := by
  obtain ⟨P, Q, hQ, happrox⟩ := caseB_ratApprox a D r M hD hr hcase
  exact governsOn_of_ratApprox a _ P Q hQ happrox

/-! ## Proposition 4.1 — case B forward: rational clopen ⟹ super-polynomial branch -/

/-- **All-order on-class governance by a fixed local series.**  If `GovC F a` and the fixed
series `L₀` agrees with `F(ofNat n)` in *every* coefficient for `n` in a class `S` (i.e. `F`
is locally constant `= L₀` on the clopen carrying `S`), then `a` is governed by `L₀` on `S`
to all orders.  This is the all-order companion of `govUpToOn_of_govC_agree`. -/
theorem governsOn_of_govC_agree (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (S : Set ℕ) (L₀ : ℚ⸨X⸩)
    (hagree : ∀ n ∈ S, ∀ k : ℤ, (F (ZHat.ofNat n)).coeff k = L₀.coeff k) :
    GovernsOn S L₀ a := by
  intro N
  obtain ⟨C, hC⟩ := hgov N
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn hnS
  have hpv : pval (F (ZHat.ofNat n)) N n = pval L₀ N n := by
    rw [pval_congr]; intro k _; exact hagree n hnS k
  rw [← hpv]; exact hn

/-- **Proposition 4.1 (rational clopen ⇒ case B).**
Let `F : C(ẑ, ℚ⸨X⸩)` be a continuous governing family with `GovC F a`, and let
`{n | n % D = r}` be a class on whose carrying clopen `F` is locally constant equal to the
rational local value `L` (`hagree`), of formal termination depth `M`
(`hterm : fFract L M = 0`, non-degenerate below `M`).  Then, given the genuine
non-degeneracy / genericity that keeps the real branch from actually terminating
(`hfloorM`, `hnonvanish`) and the case-A conclusion up to depth `M` on the class
(`hB1`, obtained by the reused case-A transport applied at `J = M`), `CaseB a D r M` holds.

This is the honest Definition-3.2 case (B): **super-polynomial growth**, not exact
termination (Remark 2.1).  The `M`-th complete quotient's fractional part decays
`o(n^{-k})` for every `k` (Lemma 3.1, `caseB_fract_decay`), so `realPQ (M+1)` grows past
every power of `n` (Lemma 3.2, `caseB_superpoly`).  `IsRat L` is equivalent to `hterm`
via `terminates_iff_isRat_uncond`.  The same `CaseB` predicate feeds the converse
(`caseB_converse`), so the two inclusions compose to the space equality. -/
theorem caseB_forward (F : C(ZHat, ℚ⸨X⸩)) (a : ℕ → ℝ) (hgov : GovC F a)
    (L : ℚ⸨X⸩) (D r M : ℕ)
    (hagree : ∀ n ∈ ({n : ℕ | n % D = r} : Set ℕ), ∀ k : ℤ,
      (F (ZHat.ofNat n)).coeff k = L.coeff k)
    (hterm : fFract L M = 0) (hnd : ∀ m < M, fFract L m ≠ 0)
    (hs : ∀ m < M, ∃ sm : ℕ, 1 ≤ sm ∧ (fFract L m).order = (sm : ℤ))
    (hint : ∀ m ≤ M, ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, pval (fFloor L m) K n = (z : ℝ))
    (hnondeg : ∀ m < M, ∃ (c : ℝ) (Md : ℕ), 0 < c ∧ ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ) ^ Md ≤ pval (fFract L m) K n ∧
          pval (fFract L m) K n ≤ 1 - c / (n : ℝ) ^ Md)
    (hfloorM : ∀ (K : ℤ), ∀ᶠ n : ℕ in atTop, n ∈ ({n : ℕ | n % D = r} : Set ℕ) →
        (⌊realGaussIter M (a n)⌋ : ℝ) = pval (fFloor L M) K n)
    (hnonvanish : ∀ᶠ n : ℕ in atTop, n ∈ ({n : ℕ | n % D = r} : Set ℕ) →
        0 < Int.fract (realGaussIter M (a n)))
    (hB1 : ∀ m ≤ M, ∃ P : Polynomial ℚ,
        (∀ n : ℕ, ∃ z : ℤ, P.eval ((n : ℕ) : ℚ) = (z : ℚ)) ∧
        (∀ᶠ n : ℕ in atTop, n % D = r →
          realPQ m (a n) = (((P.eval ((n : ℕ) : ℚ)) : ℚ) : ℝ))) :
    CaseB a D r M := by
  have hgovOn : GovernsOn ({n : ℕ | n % D = r} : Set ℕ) L a :=
    governsOn_of_govC_agree F a hgov _ L hagree
  refine ⟨hB1, ?_⟩
  exact caseB_superpoly a ({n : ℕ | n % D = r} : Set ℕ) M
    (caseB_fract_decay a L _ M hgovOn hterm hnd hs hint hnondeg hfloorM) hnonvanish

end QPCF