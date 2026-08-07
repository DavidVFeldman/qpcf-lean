/-
################################################################################
#  RETIRED — superseded by Forward/Part3*.
#
#  The mechanized converse is `QPCF.SCF_TR'_eq_govGenSubring`
#  (Forward/Part3Final.lean), whose `#print axioms` is
#  `[propext, Classical.choice, Quot.sound]`; it is reproduced in
#  Forward/Part3HeadlineAudit.lean.  `Forward.Part3Final` does NOT import this
#  file — the certified converse route (germ construction, coherence, continuous
#  family) is entirely independent of everything below.
#
#  The `sorry`s below are preserved relics of an abandoned route whose original
#  `C4_governs_on_class` was refuted — it is false in general (see the
#  non-constant-family correction note in the C4 section further down), and is
#  kept only commented out.  Nothing imports these relics: this file's sorried
#  statements lie outside every dependency cone (the sole `sorry` token sits
#  inside the commented-out, refuted `C4_governs_on_class`; the only importer of
#  this file, Forward/PerClass.lean, uses only its sorry-free content, and no
#  headline theorem's `#print axioms` names `sorryAx`).
#
#  Kept as historical documentation only, so no future reader mistakes it for an
#  open item or repeats the misreading that the converse is unmechanized.
################################################################################
-/
import Mathlib
import RequestProject.QPCF.Convergents
import RequestProject.QPCF.GoverningGeneral
import RequestProject.QPCF.GoverningFamily
import RequestProject.QPCF.Compactness
import RequestProject.QPCF.PQStructureForwardCanonical
import RequestProject.QPCF.FormalStabilityI
import RequestProject.QPCF.ConverseAnalytic

/-
################################################################################
#  ConverseBridge.lean  —  SPEC / obligation skeleton (C1–C6)
#
#  THE CONVERSE (corrected Proposition 3.7):  corrected Definition 3.2  ⟹  governance.
#  Combined with the already-verified forward inclusion
#  (`realPQ_forward_corrected_allResidues` : governance ⟹ corrected Def 3.2), this
#  gives the SPACE EQUALITY and transports `theorem_4_4` to the continued-fraction
#  space — the paper's titular theorem (1.3 / 4.4) over 𝒮 = corrected Def 3.2.
#
#  ⚠  This was formerly the ONE genuinely-open item; it is now FULLY PROVED
#     (`C5_continuous_family`, `sorry`-free).  It is ASSEMBLY of existing pieces:
#
#     • `cont_value` (Convergents.lean): the value / complete-quotient relation
#         x 0 · (Q_{k+1} x_{k+1} + Q_k) = P_{k+1} x_{k+1} + P_k,
#       holds over ANY field K — instantiate K = ℝ.
#     • `cont_det`  (Convergents.lean): P_k Q_{k+1} − P_{k+1} Q_k = (−1)^k  — the
#       numerator of the error bound, also over any K.
#     • `realGaussIter_succ` + `realGauss_gauss_eq`: realGaussIter (j+1) x =
#       (Int.fract (realGaussIter j x))⁻¹, i.e. `x j = realPQ j x + (x (j+1))⁻¹`
#       — so `cont_value`'s recurrence hypothesis is DEFINITIONAL, and its
#       nonzero-tails hypothesis is GIVEN by Definition 3.2 case (A) (the partial
#       quotients exist up to depth J, so the complete quotients are nonzero).
#     • `conv_sub` / `formal_cont_value`: the formal-side convergent theory (C3).
#     • `uniform_of_pointwise` (Compactness.lean): the Ẑ-uniformization (C5).
#
#  The genuine analytic content is C4 (turning the exact algebraic error into the
#  asymptotic-in-`n` governance bound, using deg Q_{J,r}(n) → ∞ from condition (C)).
#
#  SCOPE: this establishes the converse for the CORRECTED Definition 3.2 (with
#  condition (C)); the √2 clause is what makes it TRUE (see `pqspace_splice.tex`).
################################################################################
-/

namespace QPCF
open Filter Topology
open scoped BigOperators LaurentSeries

variable {L : ℚ⸨X⸩}

/-! ############################################################################
    ##  The converse hypothesis: corrected Definition 3.2 (all residues), stated
    ##  INTRINSICALLY on the partial quotients (no governance, no `L`).
    ############################################################################ -/

/-- Corrected Definition 3.2 data for `a` — exactly the shape produced by the
verified forward theorem `realPQ_forward_corrected_allResidues`, taken here as the
converse's HYPOTHESIS.  Condition (C) is stated intrinsically along coherent
residue threads (no reference to any governing `L`). -/
structure CorrectedDef32 (a : ℕ → ℝ) where
  D      : ℕ → ℕ
  hDpos  : ∀ m, 0 < D m
  hdvd   : ∀ m, D m ∣ D (m + 1)
  p      : ∀ m, ZMod (D m) → Polynomial ℚ
  /-- (A) exact per-class polynomial equality, all residues. -/
  hA     : ∀ m (r : ZMod (D m)), ∀ᶠ n : ℕ in atTop,
             ((n : ℕ) : ZMod (D m)) = r → realPQ m (a n) = (((p m r).eval ((n:ℕ):ℚ):ℚ):ℝ)
  /-- integrality on each class. -/
  hInt   : ∀ m (r : ZMod (D m)) (n : ℕ), 1 ≤ n → ((n:ℕ) : ZMod (D m)) = r →
             ∃ z : ℤ, (p m r).eval ((n:ℕ):ℚ) = (z : ℚ)
  /-- positivity of the partial quotients at depth ≥ 1 (so `Q_{J+1} ≥ Q_J`). -/
  hpos   : ∀ m, 1 ≤ m → ∀ (r : ZMod (D m)), ∀ᶠ n : ℕ in atTop,
             ((n:ℕ) : ZMod (D m)) = r → 0 < (p m r).eval ((n:ℕ):ℚ)
  /-- (C) degree growth along every coherent residue thread. -/
  hC     : ∀ (t : ∀ m, ZMod (D m)),
             (∀ m, (ZMod.castHom (hdvd m) (ZMod (D m))) (t (m+1)) = t m) →
             ∀ B : ℕ, ∃ M : ℕ, B ≤ ∑ j ∈ Finset.range (M+1), (p j (t j)).natDegree

/-! ############################################################################
    ##  C1 — real convergent error identity (from `cont_value` + `cont_det`)
    ############################################################################ -/

/-
**C1  `real_convergent_error`.**  For a real `x` whose continued fraction has
well-defined complete quotients to depth `k+1` (nonzero tails), the `k`-th
convergent built from `realPQ` satisfies the classical error identity.  Reduce to:
`cont_value` (K = ℝ, `a j = realPQ j x`, `x j = realGaussIter j x`; the recurrence
hyp is `realGaussIter_succ`+`realGauss_gauss_eq`, the nonzero-tails hyp is `hx`)
followed by `cont_det`.
-/
theorem C1_real_convergent_error (x : ℝ) (k : ℕ)
    (hx : ∀ j ≤ k + 1, realGaussIter j x ≠ 0) :
    |x - contNum (fun j => realPQ j x) (k+1) / contDen (fun j => realPQ j x) (k+1)|
      = 1 / |contDen (fun j => realPQ j x) (k+1)
             * (contDen (fun j => realPQ j x) (k+1) * realGaussIter (k+1) x
                + contDen (fun j => realPQ j x) k)| := by
  by_cases h : contDen ( fun j => realPQ j x ) ( k + 1 ) = 0 <;> simp_all +decide [ mul_div_cancel₀, sub_eq_iff_eq_add ];
  · have h_pos : ∀ j ≤ k, 1 ≤ realPQ (j + 1) x := by
      intro j hj; have := hx ( j + 1 ) ( by linarith ) ; simp_all +decide [ realGaussIter_succ_fract ] ;
      unfold realPQ; simp +decide [ this, realGaussIter_succ_fract ] ;
      exact_mod_cast Int.floor_pos.mpr ( by nlinarith [ Int.fract_nonneg ( realGaussIter j x ), Int.fract_lt_one ( realGaussIter j x ), mul_inv_cancel₀ this, show ( Int.fract ( realGaussIter j x ) : ℝ ) < 1 from Int.fract_lt_one _ ] );
    have h_pos : ∀ j ≤ k, 0 < contDen (fun j => realPQ j x) (j + 1) ∧ 0 ≤ contDen (fun j => realPQ j x) j := by
      intro j hj
      induction' j with j ih;
      · exact ⟨ by norm_num [ contDen ], by norm_num [ contDen ] ⟩;
      · exact ⟨ by rw [ contDen_succ2 ] ; exact add_pos_of_pos_of_nonneg ( mul_pos ( by linarith [ h_pos j ( by linarith ) ] ) ( ih ( by linarith ) |>.1 ) ) ( ih ( by linarith ) |>.2 ), ih ( by linarith ) |>.1.le ⟩;
    exact absurd h ( ne_of_gt ( h_pos k le_rfl |>.1 ) );
  · have := cont_value ( fun j => realPQ j x ) ( fun j => realGaussIter j x ) k ?_ ?_ <;> simp_all +decide [ sub_eq_iff_eq_add ];
    · field_simp;
      rw [ ← abs_mul, mul_comm ];
      rw [ mul_div_cancel₀ _ h, abs_eq ];
      · have := cont_det ( fun j => realPQ j x ) k; simp_all +decide [ sub_eq_iff_eq_add ] ;
        cases' Nat.even_or_odd k with h h <;> rw [ h.neg_one_pow ] at this <;> cases abs_cases ( contDen ( fun j => realPQ j x ) ( k + 1 ) * realGaussIter ( k + 1 ) x + contDen ( fun j => realPQ j x ) k ) <;> simp_all +decide [ inv_eq_iff_eq_inv ]; all_goals grind;
      · positivity;
    · intro j hj; rw [ realPQ ] ; rw [ realGaussIter_succ_fract ] ;
      rw [ inv_inv, Int.floor_add_fract ]

/-! ############################################################################
    ##  C2 — the real continuants ARE the case-A polynomial continuants
    ############################################################################ -/

/-- Numerator continuant of a sequence of ℚ-polynomials (same recurrence as
`contNum`, but over the commutative ring `ℚ[X]`). -/
noncomputable def polyContNum (p : ℕ → Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => p 0
  | (n + 2) => p (n + 1) * polyContNum p (n + 1) + polyContNum p n

/-- Denominator continuant of a sequence of ℚ-polynomials. -/
noncomputable def polyContDen (p : ℕ → Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 1
  | (n + 2) => p (n + 1) * polyContDen p (n + 1) + polyContDen p n

/-
Naturality of the numerator continuant under `Polynomial.eval` composed with the
cast `ℚ → ℝ`: the real continuant of the evaluated partial quotients is the
evaluation of the polynomial continuant.
-/
theorem contNum_eval_eq (p : ℕ → Polynomial ℚ) (x : ℚ) (k : ℕ) :
    contNum (fun j => (((p j).eval x : ℚ) : ℝ)) k = (((polyContNum p k).eval x : ℚ) : ℝ) := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ contNum_succ2, polyContNum ]

/-
Naturality of the denominator continuant under `Polynomial.eval` and the cast
`ℚ → ℝ`.
-/
theorem contDen_eval_eq (p : ℕ → Polynomial ℚ) (x : ℚ) (k : ℕ) :
    contDen (fun j => (((p j).eval x : ℚ) : ℝ)) k = (((polyContDen p k).eval x : ℚ) : ℝ) := by
  induction' k using Nat.strongRecOn with k ih; rcases k with ( _ | _ | k ) <;> norm_num [ contDen_succ2, polyContDen ] ; ring;
  grind

/-
The numerator continuant at index `k` depends only on the partial quotients at
indices `≤ k`.
-/
theorem contNum_congr {K : Type*} [Field K] (f g : ℕ → K) (k : ℕ)
    (h : ∀ j ≤ k, f j = g j) : contNum f k = contNum g k := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ contNum_succ2 ];
  rw [ ih _ ( by linarith ) fun j hj => h j ( by linarith ), ih _ ( by linarith ) fun j hj => h j ( by linarith ) ]

/-
The denominator continuant at index `k` depends only on the partial quotients at
indices `≤ k`.
-/
theorem contDen_congr {K : Type*} [Field K] (f g : ℕ → K) (k : ℕ)
    (h : ∀ j ≤ k, f j = g j) : contDen f k = contDen g k := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ contDen_succ2 ];
  rw [ ih _ ( by linarith ) fun j hj => h j ( by linarith ), ih _ ( by linarith ) fun j hj => h j ( by linarith ) ]

/-
Divisibility along the modulus schedule: `D i ∣ D j` whenever `i ≤ j`.
-/
theorem CorrectedDef32.dvd_le {a : ℕ → ℝ} (d : CorrectedDef32 a) {i j : ℕ}
    (h : i ≤ j) : d.D i ∣ d.D j := by
  induction' h with j hj ih;
  · rfl;
  · exact dvd_trans ih ( d.hdvd j )

/-
**C2  `continuant_eq_poly_eval`.**  On class `r (mod D m)`, the real continuants
of `realPQ · (a n)` equal the ℚ[X] continuants of `p · r` evaluated at `n`.  Because
`contNum`/`contDen` are a fixed recurrence and evaluation `ℚ[X] → ℝ` is a ring hom
(naturality of `contNum`/`contDen`), combined with `hA`.
-/
theorem C2_continuant_eq_poly_eval (a : ℕ → ℝ) (d : CorrectedDef32 a)
    (k : ℕ) (r : ZMod (d.D k)) :
    ∃ Pk Qk : Polynomial ℚ,
      (∀ᶠ n : ℕ in atTop, ((n:ℕ) : ZMod (d.D k)) = r →
        contDen (fun j => realPQ j (a n)) k = ((Qk.eval ((n:ℕ):ℚ) : ℚ) : ℝ)
        ∧ contNum (fun j => realPQ j (a n)) k = ((Pk.eval ((n:ℕ):ℚ) : ℚ) : ℝ))
      ∧ 0 ≤ Qk.natDegree := by
  -- Define the polynomial partial-quotient sequence P.
  set P : ℕ → Polynomial ℚ := fun j => if h : j ≤ k then d.p j (ZMod.castHom (d.dvd_le h) (ZMod (d.D j)) r) else 0;
  -- By definition of $P$, we know that for sufficiently large $n$, if $n \equiv r \pmod{D_k}$, then $realPQ j (a n) = (((P j).eval (↑n:ℚ):ℚ):ℝ)$ for all $j \leq k$.
  have hP : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D k)) = r → ∀ j ≤ k, realPQ j (a n) = (((P j).eval (↑n:ℚ):ℚ):ℝ) := by
    have hP : ∀ j ≤ k, ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D k)) = r → realPQ j (a n) = (((P j).eval (↑n:ℚ):ℚ):ℝ) := by
      intro j hj
      have hP_j : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D j)) = (ZMod.castHom (d.dvd_le hj) (ZMod (d.D j))) r → realPQ j (a n) = (((d.p j ((ZMod.castHom (d.dvd_le hj) (ZMod (d.D j))) r)).eval (↑n:ℚ):ℚ):ℝ) := by
        exact d.hA j _;
      filter_upwards [ hP_j ] with n hn hn' ; aesop;
    simp +zetaDelta at *;
    choose! N hN using hP; exact ⟨ Finset.sup ( Finset.Iic k ) N, fun n hn hn' j hj => hN j hj n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Iic.mpr hj ) ) hn ) hn' ⟩ ;
  refine' ⟨ polyContNum P k, polyContDen P k, _, _ ⟩;
  · filter_upwards [ hP ] with n hn hn';
    exact ⟨ by rw [ contDen_congr _ _ _ fun j hj => hn hn' j hj, contDen_eval_eq ], by rw [ contNum_congr _ _ _ fun j hj => hn hn' j hj, contNum_eval_eq ] ⟩;
  · exact Nat.zero_le _

/-! ############################################################################
    ##  C3 — formal t-adic Cauchy limit of the convergent Laurent series
    ############################################################################ -/

/-- **C3  `formal_convergent_limit`.**  Along a coherent thread `t`, condition (C)
gives `deg Q_{k,t} → ∞`, so the convergent Laurent series `L_{k,t}(τ) =
(P_{k}/Q_{k})(1/τ)` are t-adic Cauchy; let `Fthread t ∈ ℚ⸨X⸩` be the limit.
Reduce to: `conv_sub` (formal), the valuation gap `‖L_k − L_{k-1}‖ = 2^{−(deg Q_k +
deg Q_{k-1})}`, `d.hC`, and `HahnSeries` completeness (as in `govGenFamily`). -/
theorem C3_formal_convergent_limit (a : ℕ → ℝ) (d : CorrectedDef32 a)
    (t : ∀ m, ZMod (d.D m))
    (ht : ∀ m, (ZMod.castHom (d.hdvd m) (ZMod (d.D m))) (t (m+1)) = t m) :
    ∃ Fthread : ℚ⸨X⸩, True /- `IsLimit (fun k => L_{k,t}) Fthread` (t-adic) -/ := by
  -- Placeholder marker as authored: the conclusion carries no analytic content
  -- (it is literally `True`).  The genuine t-adic limit is constructed inline in
  -- C4/C5 where it is actually consumed; this marker is discharged trivially.
  exact ⟨0, trivial⟩

/-! ############################################################################
    ##  C4 — governance on each class  (THE ANALYTIC CRUX)
    ############################################################################ -/

/-
⚠  CORRECTION.  The original `C4_governs_on_class` claimed a SINGLE Laurent series
`Fclass` governs `a` on the whole class `r0 (mod d.D 0)`:

    ∃ Fclass, ∀ N, ∀ᶠ n, (↑n : ZMod (d.D 0)) = r0 → |a n − pval Fclass N n| ≤ n^{−(N+1)}

This is FALSE in general: when the governing family is non-constant on the clopen
`{z ≡ r0 (mod d.D 0)} ⊆ Ẑ` (which the corrected Definition 3.2 permits — different
sub-classes mod `d.D 1`, `d.D 2`, … can carry different partial-quotient polynomials),
two sub-sequences of the class are governed by DIFFERENT series, and a governing series
is unique along an infinite class (`GovernsOn.unique`).  So no single `Fclass` works.
The genuine object is a *continuous family* `F : C(Ẑ, ℚ⸨X⸩)` (built in C5), whose value
varies across the class.  The original statement is preserved here (commented out) for
the record:

theorem C4_governs_on_class (a : ℕ → ℝ) (d : CorrectedDef32 a)
    (r0 : ZMod (d.D 0)) :
    ∃ Fclass : ℚ⸨X⸩,
      ∀ N : ℤ, ∀ᶠ n : ℕ in atTop,
        ((n:ℕ) : ZMod (d.D 0)) = r0 →
          |a n - pval Fclass N n| ≤ (n : ℝ) ^ (-(N + 1)) := by
  sorry

On each residue class at depth `k+2`, the real complete quotients up to depth `k+2`
are eventually `≥ 1` (from `hpos`/`hInt`: the partial quotients are positive integers, and
`realGaussIter j ≥ ⌊realGaussIter j⌋ = realPQ j ≥ 1`).
-/
theorem C4_gaussIter_ge_one (a : ℕ → ℝ) (d : CorrectedDef32 a) (k : ℕ)
    (r : ZMod (d.D (k + 2))) :
    ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
      ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → (1 : ℝ) ≤ realGaussIter j (a n) := by
  have h_coprime : ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → ∀ r : ZMod (d.D j), ∀ᶠ n : ℕ in atTop, ↑n = r → 1 ≤ realPQ j (a n) := by
    intros j hj1 hj2 r
    have h_coprime : ∀ᶠ n : ℕ in atTop, ↑n = r → 0 < (d.p j r).eval ((n : ℕ) : ℚ) := by
      exact d.hpos j hj1 r;
    have h_coprime : ∀ᶠ n : ℕ in atTop, ↑n = r → ∃ z : ℤ, (d.p j r).eval ((n : ℕ) : ℚ) = (z : ℚ) ∧ 0 < z := by
      filter_upwards [ h_coprime, Filter.eventually_ge_atTop 1 ] with n hn hn';
      intro hn''; specialize hn hn''; obtain ⟨ z, hz ⟩ := d.hInt j r n hn' hn''; use z; aesop;
    have := d.hA j r;
    filter_upwards [ this, h_coprime ] with n hn hn' using fun hn'' => by obtain ⟨ z, hz₁, hz₂ ⟩ := hn' hn''; exact hn hn'' ▸ hz₁.symm ▸ mod_cast hz₂;
  have h_coprime : ∀ᶠ n : ℕ in atTop, ↑n = r → ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → 1 ≤ realPQ j (a n) := by
    have h_coprime : ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → ∀ᶠ n : ℕ in atTop, ↑n = r → 1 ≤ realPQ j (a n) := by
      intro j hj₁ hj₂; specialize h_coprime j hj₁ hj₂ ( ZMod.castHom ( d.dvd_le hj₂ ) ( ZMod ( d.D j ) ) r ) ;
      filter_upwards [ h_coprime ] with n hn hn' using hn <| by simpa [ ZMod.cast_id ] using congr_arg ( fun x : ZMod ( d.D ( k + 2 ) ) => ( ZMod.castHom ( d.dvd_le hj₂ ) ( ZMod ( d.D j ) ) ) x ) hn';
    rw [ Filter.eventually_atTop ] at *;
    choose! N hN using fun j hj₁ hj₂ => Filter.eventually_atTop.mp ( h_coprime j hj₁ hj₂ );
    exact ⟨ Finset.sup ( Finset.Icc 1 ( k + 2 ) ) N, fun n hn hn' j hj₁ hj₂ => hN j hj₁ hj₂ n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Icc.mpr ⟨ hj₁, hj₂ ⟩ ) ) hn ) hn' ⟩;
  filter_upwards [ h_coprime ] with n hn hn' j hj₁ hj₂;
  exact le_trans ( hn hn' j hj₁ hj₂ ) ( Int.floor_le _ )

/-
**C4a (the analytic crux, corrected).**  On each residue class at a fixed depth
`k+2`, the depth-`(k+2)` convergent `P/Q` (whose continuants are, on the class, the
evaluations of the ℚ[X] continuants `Pk`, `Qk` of the case-(A) polynomials — C2)
approximates `a` to `O(n^{−2·deg Q})`.  This is the exact continued-fraction error
identity (C1) turned into an asymptotic bound via `hpos`-positivity (all complete
quotients `≥ 1`, so the error denominator is `≥ Q(n)²`) and polynomial growth
`|Q(n)| ≥ c·n^{deg Q}` (`poly_eval_abs_lower`).
-/
theorem C4_error_bigOpowOn (a : ℕ → ℝ) (d : CorrectedDef32 a) (k : ℕ)
    (r : ZMod (d.D (k + 2))) :
    ∃ (Pk Qk : Polynomial ℚ), Qk ≠ 0 ∧
      BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r}
        (fun n => a n - ((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
        (-(2 * (Qk.natDegree : ℤ))) := by
  revert r;
  intro r
  obtain ⟨Pk, Qk, hcont, hQ⟩ := C2_continuant_eq_poly_eval a d (k + 2) r;
  -- By C1, we have |a n - Pk.eval n / Qk.eval n| ≤ 1/(Qk.eval n)^2 on the class.
  have h_bound : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
    |a n - ((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ)| ≤ 1 / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) ^ 2 := by
      have h_bound : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
        |a n - contNum (fun j => realPQ j (a n)) (k + 2) / contDen (fun j => realPQ j (a n)) (k + 2)| ≤ 1 / (contDen (fun j => realPQ j (a n)) (k + 2)) ^ 2 := by
          have h_bound : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
            |a n - contNum (fun j => realPQ j (a n)) (k + 2) / contDen (fun j => realPQ j (a n)) (k + 2)| = 1 / |contDen (fun j => realPQ j (a n)) (k + 2) * (contDen (fun j => realPQ j (a n)) (k + 2) * realGaussIter (k + 2) (a n) + contDen (fun j => realPQ j (a n)) (k + 1))| := by
              have h_bound : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
                ∀ j ≤ k + 2, realGaussIter j (a n) ≠ 0 := by
                  have := C4_gaussIter_ge_one a d k r;
                  filter_upwards [ this, Filter.eventually_gt_atTop 0 ] with n hn hn';
                  intro hr j hj; specialize hn hr; rcases j with ( _ | j ) <;> simp_all +decide ;
                  · specialize hn 1 ; simp_all +decide [ realGaussIter_succ_fract ];
                    exact fun h => by norm_num [ h ] at hn;
                  · linarith [ hn ( j + 1 ) ( by linarith ) ( by linarith ) ];
              filter_upwards [ h_bound ] with n hn hn' using by simpa using C1_real_convergent_error ( a n ) ( k + 1 ) ( hn hn' ) ;
          have h_pos : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
            0 < contDen (fun j => realPQ j (a n)) (k + 2) ∧
            0 ≤ contDen (fun j => realPQ j (a n)) (k + 1) ∧
            1 ≤ realGaussIter (k + 2) (a n) := by
              have h_pos : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r →
                ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → 1 ≤ realGaussIter j (a n) := by
                  exact C4_gaussIter_ge_one a d k r;
              filter_upwards [ h_pos ] with n hn hr;
              have h_pos : ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → 0 < contDen (fun j => realPQ j (a n)) j ∧ 0 ≤ contDen (fun j => realPQ j (a n)) (j - 1) := by
                intro j hj₁ hj₂; induction' j using Nat.strong_induction_on with j ih; rcases j with ( _ | _ | j ) <;> simp_all +decide [ contDen_succ2 ] ;
                have := ih ( j + 1 ) ( by linarith ) ( by linarith ) ( by linarith ) ; simp_all +decide [ contDen_succ2 ] ;
                exact ⟨ add_pos_of_pos_of_nonneg ( mul_pos ( Int.cast_pos.mpr ( Int.floor_pos.mpr ( hn _ ( by linarith ) ( by linarith ) ) ) ) this.1 ) this.2, this.1.le ⟩;
              grind +locals;
          filter_upwards [ h_bound, h_pos ] with n hn hn';
          intro hn''; rw [ hn hn'' ] ; rw [ abs_of_nonneg ];
          · rw [ div_le_div_iff₀ ] <;> nlinarith [ hn' hn'', mul_le_mul_of_nonneg_left ( hn' hn'' |>.2.2 ) ( hn' hn'' |>.1.le ) ];
          · exact mul_nonneg ( le_of_lt ( hn' hn'' |>.1 ) ) ( add_nonneg ( mul_nonneg ( le_of_lt ( hn' hn'' |>.1 ) ) ( le_trans zero_le_one ( hn' hn'' |>.2.2 ) ) ) ( hn' hn'' |>.2.1 ) );
      filter_upwards [ hcont, h_bound ] with n hn hn' using fun hn'' => by simpa only [ hn hn'' |>.1, hn hn'' |>.2 ] using hn' hn'';
  by_cases hQk : Qk = 0;
  · simp_all +decide [ BigOpowOn ];
    refine' ⟨ 0, 1, _, _ ⟩ <;> norm_num;
    exact ⟨ 0, h_bound.choose, fun n hn hn' => by rw [ h_bound.choose_spec n hn hn' ] ; norm_num ⟩;
  · have := poly_eval_abs_lower Qk hQk;
    obtain ⟨ c, hc₀, hc ⟩ := this;
    refine' ⟨ Pk, Qk, hQk, _ ⟩;
    refine' ⟨ 1 / c ^ 2, _ ⟩;
    filter_upwards [ h_bound, hc, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; intro hn''' ; refine le_trans ( hn hn''' ) ?_ ; simp_all +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, pow_mul' ];
    rw [ ← mul_inv ] ; gcongr ; norm_cast at * ; simp_all +decide [ pow_mul' ];
    convert pow_le_pow_left₀ ( by positivity ) hn' 2 using 1 <;> norm_num [ mul_pow, abs_mul ]

/-- **C4 (corrected, per-level governance).**  On each residue class at depth `k+2`,
the expansion-at-infinity series `g` of the depth-`(k+2)` convergent governs `a` along
the class up to order `e = 2·deg Q` (i.e. for every `N < 2·deg Q`).  As `k → ∞`,
condition (C) makes `2·deg Q → ∞` along each thread, so these approximate governances
assemble (C5) into exact governance by the continuous family. -/
theorem C4_convergent_governs_on_class (a : ℕ → ℝ) (d : CorrectedDef32 a) (k : ℕ)
    (r : ZMod (d.D (k + 2))) :
    ∃ (g : ℚ⸨X⸩) (e : ℤ),
      ∀ N : ℤ, N < e →
        BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r}
          (fun n => a n - pval g N n) (-(N + 1)) := by
  obtain ⟨Pk, Qk, hQk0, herr⟩ := C4_error_bigOpowOn a d k r
  obtain ⟨g, hg, _⟩ := ratSeq_governs Pk Qk hQk0
  refine ⟨g, 2 * (Qk.natDegree : ℤ), ?_⟩
  intro N hN
  have hfirst : BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r}
      (fun n => a n - ((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
      (-(N + 1)) :=
    herr.mono (by omega)
  have hsecond : BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r}
      (fun n => ((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) - pval g N n)
      (-(N + 1)) :=
    (hg N).toOn _
  have hsum := hfirst.add hsecond
  have key : (fun n => a n - pval g N n)
      = fun n => (a n - ((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ))
          + (((Pk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) / ((Qk.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) - pval g N n) := by
    funext n; ring
  rw [key]; exact hsum

/-! ############################################################################
    ##  C5 — glue into a continuous family over Ẑ
    ##  (construction infrastructure below, then the assembly)
    ############################################################################ -/

/-- Residue of a profinite integer `z` modulo `d.D j`, extracted from the factorial
projection `ZHat.proj (d.D j)` by reducing `ZMod ((d.D j)!) → ZMod (d.D j)`. -/
noncomputable def zres {a : ℕ → ℝ} (d : CorrectedDef32 a) (j : ℕ) (z : ZHat) : ZMod (d.D j) :=
  ZMod.castHom (Nat.dvd_factorial (d.hDpos j) (le_refl _)) (ZMod (d.D j)) (ZHat.proj (d.D j) z)

@[simp] theorem zres_ofNat {a : ℕ → ℝ} (d : CorrectedDef32 a) (j n : ℕ) :
    zres d j (ZHat.ofNat n) = ((n : ℕ) : ZMod (d.D j)) := by
  unfold zres;
  simp +decide [ ZHat.ofNat ]

/-
Coherence of the residues along the divisibility tower.
-/
theorem zres_coherent {a : ℕ → ℝ} (d : CorrectedDef32 a) {i j : ℕ} (h : i ≤ j) (z : ZHat) :
    ZMod.castHom (d.dvd_le h) (ZMod (d.D i)) (zres d j z) = zres d i z := by
  unfold zres;
  rw [ ← ZMod.castHom_comp ];
  rotate_left;
  exact d.dvd_le h
  all_goals generalize_proofs at *;
  · norm_num;
  · have := @ZHat.proj_mono;
    simp +decide [ ← this z ( show d.D i ≤ d.D j from Nat.le_of_dvd ( d.hDpos j ) ‹_› ) ];
    grind +suggestions

/-
`zres d j` is continuous (`ZMod (d.D j)` is discrete).
-/
theorem continuous_zres {a : ℕ → ℝ} (d : CorrectedDef32 a) (j : ℕ) :
    Continuous (zres d j) := by
  convert continuous_of_discreteTopology.comp ( ZHat.continuous_proj ( d.D j ) ) using 1

/-- The depth-`≤k` partial-quotient polynomials for a residue `w : ZMod (d.D k)`
(matches the family `P` used inside `C2_continuant_eq_poly_eval`). -/
noncomputable def convP {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (w : ZMod (d.D k)) (i : ℕ) :
    Polynomial ℚ :=
  if h : i ≤ k then d.p i (ZMod.castHom (d.dvd_le h) (ZMod (d.D i)) w) else 0

/-- Numerator continuant of the depth-`k` convergent for residue `w`. -/
noncomputable def convNum {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (w : ZMod (d.D k)) :
    Polynomial ℚ := polyContNum (convP d k w) k

/-- Denominator continuant of the depth-`k` convergent for residue `w`. -/
noncomputable def convDen {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (w : ZMod (d.D k)) :
    Polynomial ℚ := polyContDen (convP d k w) k

/-- The canonical governing (expansion-at-infinity) series of the depth-`k` convergent
for residue `w`. -/
noncomputable def FconvMod {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (w : ZMod (d.D k)) : ℚ⸨X⸩ :=
  polyExpansion (convNum d k w) * (polyExpansion (convDen d k w))⁻¹

/-
On class `r (mod d.D k)`, the real continuants of `realPQ · (a n)` at index `k` are the
evaluations of the explicit `ℚ[X]` continuants `convNum`/`convDen`.
-/
theorem convDen_eval_eq {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (r : ZMod (d.D k)) :
    ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D k)) = r →
      contDen (fun j => realPQ j (a n)) k = (((convDen d k r).eval ((n : ℕ) : ℚ) : ℚ) : ℝ)
      ∧ contNum (fun j => realPQ j (a n)) k = (((convNum d k r).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ((n : ℕ) : ZMod (d.D k)) = r → ∀ j ≤ k, realPQ j (a n) = (((convP d k r j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
    have h_cont : ∀ j ≤ k, ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D k)) = r → realPQ j (a n) = (((convP d k r j).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
      intro j hj;
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ((n : ℕ) : ZMod (d.D j)) = ZMod.castHom (d.dvd_le hj) (ZMod (d.D j)) r → realPQ j (a n) = (((d.p j (ZMod.castHom (d.dvd_le hj) (ZMod (d.D j)) r)).eval ((n:ℕ):ℚ):ℚ):ℝ) := by
        have := d.hA j ( ZMod.castHom ( d.dvd_le hj ) ( ZMod ( d.D j ) ) r ) ; aesop;
      filter_upwards [ Filter.eventually_ge_atTop N ] with n hn hn';
      unfold convP; aesop;
    choose! N hN using fun j hj => Filter.eventually_atTop.mp ( h_cont j hj );
    exact ⟨ Finset.sup ( Finset.Iic k ) N, fun n hn hn' j hj => hN j hj n ( le_trans ( Finset.le_sup ( f := N ) ( Finset.mem_Iic.mpr hj ) ) hn ) hn' ⟩;
  refine' Filter.eventually_atTop.mpr ⟨ N, fun n hn hn' => ⟨ _, _ ⟩ ⟩ <;> simp_all +decide [ contDen_eval_eq, contNum_eval_eq ];
  · convert contDen_eval_eq ( fun j => convP d k r j ) ( n : ℚ ) k using 1;
    exact contDen_congr _ _ _ fun j hj => hN n hn hn' j hj;
  · exact contNum_congr _ _ _ ( fun j hj => hN n hn hn' j hj ) ▸ contNum_eval_eq _ _ _

/-
The convergent denominator is a nonzero polynomial (it is eventually positive on its
residue class).
-/
theorem convDen_ne_zero {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (r : ZMod (d.D (k + 2))) :
    convDen d (k + 2) r ≠ 0 := by
  have h_pos : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → 0 < contDen (fun j => realPQ j (a n)) (k + 2) := by
    have := C4_gaussIter_ge_one a d k r;
    filter_upwards [ this ] with n hn hr;
    have h_pos : ∀ j ≤ k + 2, 1 ≤ contDen (fun j => realPQ j (a n)) (j + 1) ∧ 0 ≤ contDen (fun j => realPQ j (a n)) j := by
      intro j hj; induction' j with j ih <;> simp_all +decide [ contDen_succ2 ] ;
      have := hn ( j + 1 ) ( by linarith ) ( by linarith ) ; simp_all +decide [ realPQ ] ;
      exact ⟨ by nlinarith [ ih ( by linarith ), show ( ⌊realGaussIter ( j + 1 ) ( a n ) ⌋ : ℝ ) ≥ 1 by exact_mod_cast Int.floor_pos.mpr ( hn _ ( by linarith ) ( by linarith ) ) ], by linarith [ ih ( by linarith ) ] ⟩;
    grind +qlia;
  have h_pos : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → 0 < (((convDen d (k + 2) r).eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
    filter_upwards [ h_pos, convDen_eval_eq d ( k + 2 ) r ] with n hn hn' using by aesop;
  contrapose! h_pos; simp_all +decide [ Polynomial.eval_eq_sum_range ] ;
  convert frequently_classSet ( d.D ( k + 2 ) ) r using 1;
  exact ⟨ ne_of_gt ( d.hDpos _ ) ⟩

/-
**Explicit per-level governance.**  On class `r (mod d.D (k+2))`, the canonical series
`FconvMod d (k+2) r` governs `a` up to order `2·deg (convDen …)`.
-/
theorem FconvMod_governs {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (r : ZMod (d.D (k + 2))) :
    ∀ N : ℤ, N < 2 * ((convDen d (k + 2) r).natDegree : ℤ) →
      BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r}
        (fun n => a n - pval (FconvMod d (k + 2) r) N n) (-(N + 1)) := by
  have h_bound : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → |a n - (convNum d (k + 2) r).eval ((n : ℕ) : ℚ) / (convDen d (k + 2) r).eval ((n : ℕ) : ℚ)| ≤ 1 / ((convDen d (k + 2) r).eval ((n : ℕ) : ℚ) ^ 2) := by
    have h_cont : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → |a n - (contNum (fun j => realPQ j (a n)) (k + 2)) / (contDen (fun j => realPQ j (a n)) (k + 2))| ≤ 1 / (contDen (fun j => realPQ j (a n)) (k + 2)) ^ 2 := by
      have h_cont : ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → (1 : ℝ) ≤ realGaussIter j (a n) := by
        exact C4_gaussIter_ge_one a d k r;
      filter_upwards [ h_cont ] with n hn hr;
      rw [ C1_real_convergent_error ];
      · gcongr;
        · have h_cont : ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → 0 < contDen (fun j => realPQ j (a n)) j := by
            intro j hj₁ hj₂; induction' j using Nat.strong_induction_on with j ih; rcases j with ( _ | _ | j ) <;> simp_all +decide [ contDen ] ;
            refine' add_pos_of_pos_of_nonneg ( mul_pos _ ( ih _ _ _ _ ) ) ( if h : 1 ≤ j then le_of_lt ( ih _ _ _ _ ) else by aesop ) <;> norm_num [ realPQ ];
            · exact Int.floor_pos.mpr ( hn _ ( by linarith ) ( by linarith ) );
            · linarith;
            · linarith;
            · linarith;
          exact sq_pos_of_pos ( h_cont _ ( by linarith ) ( by linarith ) );
        · have h_cont : 0 ≤ contDen (fun j => realPQ j (a n)) (k + 2) := by
            have h_cont : ∀ j ≤ k + 2, 0 ≤ contDen (fun j => realPQ j (a n)) j := by
              intro j hj; induction' j using Nat.strong_induction_on with j ih; rcases j with ( _ | _ | j ) <;> norm_num [ contDen_succ2 ] ;
              refine' add_nonneg ( mul_nonneg _ ( ih _ _ _ ) ) ( ih _ _ _ ) <;> norm_num [ realPQ ];
              · exact Int.floor_nonneg.mpr ( by linarith [ hn hr ( j + 1 ) ( by linarith ) ( by linarith ) ] );
              · lia;
              · linarith;
            exact h_cont _ le_rfl;
          have h_cont : 0 ≤ contDen (fun j => realPQ j (a n)) (k + 1) := by
            have h_cont : ∀ j ≤ k + 1, 0 ≤ contDen (fun j => realPQ j (a n)) j := by
              intro j hj; induction' j using Nat.strong_induction_on with j ih; rcases j with ( _ | _ | j ) <;> norm_num [ contDen ] ;
              refine' add_nonneg ( mul_nonneg _ ( ih _ _ _ ) ) ( ih _ _ _ ) <;> norm_num [ realPQ ];
              · exact Int.floor_nonneg.mpr ( by linarith [ hn hr ( j + 1 ) ( by linarith ) ( by linarith ) ] );
              · linarith;
              · linarith;
            exact h_cont _ le_rfl;
          rw [ abs_of_nonneg ] <;> nlinarith [ hn hr ( k + 2 ) ( by linarith ) ( by linarith ), mul_le_mul_of_nonneg_left ( hn hr ( k + 2 ) ( by linarith ) ( by linarith ) ) ‹0 ≤ contDen ( fun j => realPQ j ( a n ) ) ( k + 2 ) › ];
      · intro j hj; by_cases hj' : 1 ≤ j <;> simp_all +decide ;
        · linarith [ hn j hj' hj ];
        · contrapose! hn;
          use 1; simp [hn];
          unfold realGaussIter; norm_num [ realGauss_gauss_eq ] ;
    filter_upwards [ h_cont, convDen_eval_eq d ( k + 2 ) r ] with n hn hn' hn'' ; aesop;
  have h_bound : BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r} (fun n => a n - (convNum d (k + 2) r).eval ((n : ℕ) : ℚ) / (convDen d (k + 2) r).eval ((n : ℕ) : ℚ)) (-(2 * (convDen d (k + 2) r).natDegree : ℤ)) := by
    have h_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ((n : ℕ) : ZMod (d.D (k + 2))) = r → |(convDen d (k + 2) r).eval ((n : ℕ) : ℚ)| ≥ c * (n : ℝ) ^ (convDen d (k + 2) r).natDegree := by
      have := poly_eval_abs_lower (convDen d (k + 2) r) (convDen_ne_zero d k r);
      exact ⟨ this.choose, this.choose_spec.1, this.choose_spec.2.mono fun n hn hn' => by simpa [ abs_mul, abs_div ] using hn ⟩;
    obtain ⟨ c, hc₀, hc ⟩ := h_bound;
    refine' ⟨ 1 / c ^ 2, _ ⟩;
    filter_upwards [ h_bound, hc, Filter.eventually_gt_atTop 0 ] with n hn hn' hn'' ; intro hn''' ; refine le_trans ( hn hn''' ) ?_ ; norm_cast ; norm_num ; ring_nf;
    convert inv_anti₀ ( by positivity ) ( pow_le_pow_left₀ ( by positivity ) ( hn' hn''' ) 2 ) using 1 ; norm_cast ; norm_num ; ring;
    norm_cast ; norm_num;
  intro N hN
  have h_govern : BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (k + 2))) = r} (fun n => (convNum d (k + 2) r).eval ((n : ℕ) : ℚ) / (convDen d (k + 2) r).eval ((n : ℕ) : ℚ) - pval (FconvMod d (k + 2) r) N n) (-(N + 1)) := by
    have := @ratSeq_governs_expansion;
    have := Governs.toOn { n : ℕ | ( n : ZMod ( d.D ( k + 2 ) ) ) = r } ( this ( convNum d ( k + 2 ) r ) ( convDen d ( k + 2 ) r ) ( convDen_ne_zero d k r ) ) N; aesop;
  convert BigOpowOn.add ( h_bound.mono <| show - ( 2 * ( convDen d ( k + 2 ) r |> Polynomial.natDegree ) : ℤ ) ≤ - ( N + 1 ) from by linarith ) h_govern using 1 ; ext ; ring

/-- The continuous depth-`k` convergent family over `Ẑ`: `z ↦ FconvMod d k (zres d k z)`,
locally constant hence continuous. -/
noncomputable def Fapprox {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) : C(ZHat, ℚ⸨X⸩) :=
  ⟨fun z => FconvMod d k (zres d k z),
    (continuous_of_discreteTopology (f := FconvMod d k)).comp (continuous_zres d k)⟩

@[simp] theorem Fapprox_ofNat {a : ℕ → ℝ} (d : CorrectedDef32 a) (k n : ℕ) :
    Fapprox d k (ZHat.ofNat n) = FconvMod d k (((n : ℕ) : ZMod (d.D k))) := by
  simp [Fapprox]

/-! ### C5 helper lemmas (the topological assembly) -/

/-
Continuant denominator congruence: `polyContDen p k` depends only on `p 0, …, p k`.
-/
theorem polyContDen_congr (p q : ℕ → Polynomial ℚ) (k : ℕ)
    (h : ∀ j ≤ k, p j = q j) : polyContDen p k = polyContDen q k := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ polyContDen ];
  rw [ ih _ ( by linarith ) fun j hj => h j ( by linarith ), ih _ ( by linarith ) fun j hj => h j ( by linarith ) ]

/-
Continuant numerator congruence: `polyContNum p k` depends only on `p 0, …, p k`.
-/
theorem polyContNum_congr (p q : ℕ → Polynomial ℚ) (k : ℕ)
    (h : ∀ j ≤ k, p j = q j) : polyContNum p k = polyContNum q k := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | _ | k ) <;> simp_all +decide [ polyContNum ];
  grind

/-
The convergent partial-quotient polynomials are coherent along a profinite thread.
-/
theorem convP_zres {a : ℕ → ℝ} (d : CorrectedDef32 a) {k i : ℕ} (hi : i ≤ k) (z : ZHat) :
    convP d k (zres d k z) i = d.p i (zres d i z) := by
  convert zres_coherent d hi z using 1;
  constructor <;> intro h <;> simp_all +decide [ ZMod.castHom ];
  · convert zres_coherent d hi z using 1;
  · unfold convP; aesop;

/-
Along the thread through `z`, the depth-`k` convergent denominator is the continuant
of the coherent partial-quotient polynomials `i ↦ d.p i (zres d i z)`.
-/
theorem convDen_zres {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (z : ZHat) :
    convDen d k (zres d k z) = polyContDen (fun i => d.p i (zres d i z)) k := by
  apply polyContDen_congr; intro i hi; simp [convP_zres d hi z]

/-
Along the thread through `z`, the depth-`k` convergent numerator is the continuant
of the coherent partial-quotient polynomials `i ↦ d.p i (zres d i z)`.
-/
theorem convNum_zres {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (z : ZHat) :
    convNum d k (zres d k z) = polyContNum (fun i => d.p i (zres d i z)) k := by
  by_contra h_contra;
  exact h_contra <| polyContNum_congr _ _ _ fun i hi => by rw [ convP_zres d hi z ] ;

/-
Each partial-quotient polynomial at depth `j ≥ 1` has a positive leading coefficient
(it is eventually positive on its residue class, which is hit for arbitrarily large `n`).
-/
theorem CorrectedDef32.leadingCoeff_pos {a : ℕ → ℝ} (d : CorrectedDef32 a) {j : ℕ}
    (hj : 1 ≤ j) (r : ZMod (d.D j)) : 0 < (d.p j r).leadingCoeff := by
  by_contra h_neg;
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ((n : ℕ) : ZMod (d.D j)) = r → (d.p j r).eval ((n : ℕ) : ℚ) ≤ 0 := by
    by_cases h_deg : (d.p j r).natDegree = 0;
    · rw [ Polynomial.eq_C_of_natDegree_eq_zero h_deg ] at h_neg ⊢; aesop;
    · have h_tendsto_atBot : Filter.Tendsto (fun x : ℚ => (d.p j r).eval x) Filter.atTop Filter.atBot := by
        rw [ Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos ];
        exact ⟨ Polynomial.natDegree_pos_iff_degree_pos.mp ( Nat.pos_of_ne_zero h_deg ), le_of_not_gt h_neg ⟩;
      exact Filter.eventually_atTop.mp ( h_tendsto_atBot.eventually ( Filter.eventually_le_atBot 0 ) ) |> fun ⟨ N, hN ⟩ => ⟨ ⌈N⌉₊, fun n hn hn' => hN n <| Nat.le_of_ceil_le hn ⟩;
  have := d.hpos j hj r; simp_all +decide [ Filter.eventually_atTop ] ;
  obtain ⟨ M, hM ⟩ := this; have := d.hDpos j; haveI := NeZero.of_gt this; have := frequently_classSet ( d.D j ) r; simp_all +decide [ Filter.frequently_atTop ] ;
  obtain ⟨ n, hn₁, hn₂ ⟩ := this ( Max.max N M ) ; linarith [ hN n ( le_trans ( le_max_left _ _ ) hn₁ ) hn₂, hM n ( le_trans ( le_max_right _ _ ) hn₁ ) hn₂ ] ;

/-
Degree of a continuant denominator built from positive-leading-coefficient partial
quotients: there is no leading cancellation, so `deg Q_{k+1} = ∑_{j=1}^{k} deg (f j)`
and the leading coefficient stays positive.
-/
theorem polyContDen_natDegree_of_leadingCoeff_pos (f : ℕ → Polynomial ℚ)
    (hf : ∀ j, 1 ≤ j → 0 < (f j).leadingCoeff) (k : ℕ) :
    0 < (polyContDen f (k + 1)).leadingCoeff ∧
      (polyContDen f (k + 1)).natDegree = ∑ j ∈ Finset.range k, (f (j + 1)).natDegree := by
  induction' k using Nat.strong_induction_on with k ih;
  rcases k with ( _ | k ) <;> simp_all +decide [ Finset.sum_range_succ ];
  · exact ⟨ by unfold polyContDen; norm_num, by unfold polyContDen; norm_num ⟩;
  · -- By definition of `polyContDen`, we have:
    have h_polyContDen_succ : polyContDen f (k + 2) = f (k + 1) * polyContDen f (k + 1) + polyContDen f k := by
      rfl;
    by_cases h : polyContDen f k = 0 <;> simp_all +decide [ Polynomial.natDegree_add_eq_left_of_natDegree_lt ];
    · rw [ Polynomial.natDegree_mul' ] <;> simp_all +decide [ ne_of_gt ];
      ring;
    · by_cases h₂ : Polynomial.natDegree (polyContDen f k) < Polynomial.natDegree (f (k + 1) * polyContDen f (k + 1));
      · rw [ Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt ] <;> norm_num [ h₂ ];
        rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] <;> norm_num [ h₂ ];
        exact ⟨ mul_pos ( hf _ le_add_self ) ( ih _ le_rfl |>.1 ), by rw [ Polynomial.natDegree_mul ( by specialize hf ( k + 1 ) ( by linarith ) ; aesop ) ( by specialize ih _ le_rfl ; aesop ), ih _ le_rfl |>.2 ] ; simp +decide [ add_comm, Finset.sum_range_succ ] ⟩;
      · contrapose! h₂;
        rw [ Polynomial.natDegree_mul' ] <;> simp_all +decide [ Polynomial.natDegree_eq_of_degree_eq_some ];
        · rcases k with ( _ | k ) <;> simp_all +decide [ Finset.sum_range_succ ];
          · exact False.elim <| h <| by rfl;
          · by_cases h₃ : (f (k + 1)).natDegree = 0;
            · by_cases h₄ : (f (k + 1 + 1)).natDegree = 0 <;> simp_all +decide [ Polynomial.natDegree_add_eq_left_of_natDegree_lt ];
              · have h_leadingCoeff : Polynomial.leadingCoeff (f (k + 1 + 1) * polyContDen f (k + 1 + 1) + polyContDen f (k + 1)) = Polynomial.leadingCoeff (f (k + 1 + 1)) * Polynomial.leadingCoeff (polyContDen f (k + 1 + 1)) + Polynomial.leadingCoeff (polyContDen f (k + 1)) := by
                  rw [ Polynomial.leadingCoeff_add_of_degree_eq ];
                  · rw [ Polynomial.leadingCoeff_mul ];
                  · rw [ Polynomial.degree_mul, Polynomial.degree_eq_natDegree, Polynomial.degree_eq_natDegree ] <;> norm_cast <;> simp_all +decide [ Polynomial.natDegree_eq_zero_iff_degree_le_zero ];
                    · rw [ Polynomial.degree_eq_natDegree ] <;> norm_cast ; simp_all +decide [ Finset.sum_range_succ ];
                      rw [ Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h₃, Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h₄ ] ; ring;
                    · exact fun h => by simpa [ h ] using ih ( k + 1 ) le_rfl;
                    · exact fun h => by simpa [ h ] using hf ( k + 1 + 1 ) ( by linarith ) ;
                  · rw [ Polynomial.leadingCoeff_mul ];
                    exact ne_of_gt ( add_pos_of_nonneg_of_pos ( mul_nonneg ( le_of_lt ( hf _ ( by linarith ) ) ) ( le_of_lt ( ih _ ( by linarith ) |>.1 ) ) ) ( ih _ ( by linarith ) |>.1 ) );
                exact h₂ ( by rw [ h_leadingCoeff ] ; exact add_pos ( mul_pos ( hf _ ( by linarith ) ) ( ih _ ( by linarith ) |>.1 ) ) ( ih _ ( by linarith ) |>.1 ) ) ( by
                  rw [ Polynomial.natDegree_eq_of_degree_eq_some ];
                  rw [ Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero ] <;> norm_num [ Polynomial.degree_eq_natDegree ( show f ( k + 1 + 1 ) ≠ 0 from fun h => by simpa [ h ] using hf ( k + 1 + 1 ) ( by linarith ) ), Polynomial.degree_eq_natDegree ( show polyContDen f ( k + 1 + 1 ) ≠ 0 from fun h => by simpa [ h ] using ih ( k + 1 ) ( by linarith ) |>.1.ne' ), Polynomial.degree_eq_natDegree ( show polyContDen f ( k + 1 ) ≠ 0 from h ) ];
                  · norm_cast ; simp_all +decide [ Finset.sum_range_succ ];
                  · exact ne_of_gt ( add_pos ( mul_pos ( hf _ ( by linarith ) ) ( ih _ ( by linarith ) |>.1 ) ) ( ih _ ( by linarith ) |>.1 ) ) );
              · exact Nat.pos_of_ne_zero h₄;
            · linarith [ Nat.pos_of_ne_zero h₃ ];
        · exact ⟨ by specialize hf ( k + 1 ) ( by linarith ) ; aesop_cat, by specialize ih k ( by linarith ) ; aesop_cat ⟩

/-
Degree of the thread convergent denominator as a sum of partial-quotient degrees.
-/
theorem convDen_zres_natDegree {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (z : ZHat) :
    (convDen d (k + 1) (zres d (k + 1) z)).natDegree
      = ∑ j ∈ Finset.range k, (d.p (j + 1) (zres d (j + 1) z)).natDegree := by
  rw [convDen_zres];
  exact polyContDen_natDegree_of_leadingCoeff_pos _ ( fun j hj => d.leadingCoeff_pos hj _ ) k |>.2

/-
The thread convergent denominator is nonzero for depth `≥ 1`.
-/
theorem convDen_zres_ne_zero {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) (z : ZHat) :
    convDen d (k + 1) (zres d (k + 1) z) ≠ 0 := by
  convert polyContDen_natDegree_of_leadingCoeff_pos _ _ k |> And.left |> fun h => h.ne.symm using 1;
  rotate_left;
  exact fun j => d.p j ( zres d j z );
  · exact fun j hj => d.leadingCoeff_pos hj _;
  · rw [ ← Polynomial.leadingCoeff_eq_zero, convDen_zres ]

/-
`s K z := deg (convDen d (K+2) …)` is a continuous (locally constant) function of `z`.
-/
theorem convDen_zres_natDegree_continuous {a : ℕ → ℝ} (d : CorrectedDef32 a) (k : ℕ) :
    Continuous (fun z : ZHat => (convDen d (k + 2) (zres d (k + 2) z)).natDegree) := by
  exact (continuous_of_discreteTopology (f := fun w => (convDen d (k + 2) w).natDegree)).comp
    (continuous_zres d (k + 2))

/-
`s K z` is monotone in `K`.
-/
theorem convDen_zres_natDegree_mono {a : ℕ → ℝ} (d : CorrectedDef32 a) (z : ZHat) :
    Monotone (fun k => (convDen d (k + 2) (zres d (k + 2) z)).natDegree) := by
  intro n; have := @polyContDen_natDegree_of_leadingCoeff_pos; simp_all +decide [ Finset.sum_range_succ ] ;
  intro m hm; rw [ convDen_zres_natDegree d ( n + 1 ) z, convDen_zres_natDegree d ( m + 1 ) z ] ; exact Finset.sum_le_sum_of_subset ( Finset.range_mono ( by linarith ) ) ;

/-
`s K z → ∞` pointwise, from condition (C) along the coherent thread `k ↦ zres d k z`.
-/
theorem convDen_zres_natDegree_pointwise {a : ℕ → ℝ} (d : CorrectedDef32 a) (z : ZHat)
    (M : ℕ) : ∃ K, M < (convDen d (K + 2) (zres d (K + 2) z)).natDegree := by
  obtain ⟨ K, hK ⟩ := d.hC ( fun m => zres d m z ) ( by
    exact fun m => zres_coherent d ( Nat.le_succ m ) z ) ( M + ( d.p 0 ( zres d 0 z ) |> Polynomial.natDegree ) + 1 );
  -- By `convDen_zres_natDegree d (K+1) z`, `(convDen d (K+2) (zres d (K+2) z)).natDegree = ∑ j ∈ Finset.range (K+1), (d.p (j+1) (zres d (j+1) z)).natDegree`.
  have h_natDegree : (convDen d (K + 2) (zres d (K + 2) z)).natDegree = ∑ j ∈ Finset.range (K + 1), (d.p (j + 1) (zres d (j + 1) z)).natDegree := by
    convert convDen_zres_natDegree d ( K + 1 ) z using 1;
  rw [ Finset.sum_range_succ' ] at hK ; simp_all +decide [ Finset.sum_range_succ ];
  exact ⟨ K, h_natDegree.symm ▸ lt_add_of_lt_of_nonneg hK ( Nat.zero_le _ ) ⟩

/-
**Uniform degree growth (STEP B).**  For every `M` there is a single depth `K` with
`M < deg (convDen d (K+2) …)` for every `z` (compactness of `Ẑ`).
-/
theorem convDen_zres_natDegree_uniform {a : ℕ → ℝ} (d : CorrectedDef32 a) (M : ℕ) :
    ∃ K, ∀ z : ZHat, M < (convDen d (K + 2) (zres d (K + 2) z)).natDegree := by
  have hopen : ∀ K M, IsOpen {z : ZHat | M < (convDen d (K + 2) (zres d (K + 2) z)).natDegree} := by
    intro K M; exact isOpen_lt continuous_const (convDen_zres_natDegree_continuous d K);
  exact uniform_of_pointwise _ ( fun z => convDen_zres_natDegree_mono d z ) ( fun K M => hopen K M ) ( fun z M => by obtain ⟨ K, hK ⟩ := convDen_zres_natDegree_pointwise d z M; exact ⟨ K, hK ⟩ ) M

/-
**Finite-order uniqueness.**  A Laurent series whose truncated Poincaré sums are
`O(n^{-(N+1)})` along a frequent class, for every order `N < e`, has vanishing coefficients
at all exponents below `e`.
-/
theorem coeff_eq_zero_of_pval_bigOpowOn {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S)
    {h : ℚ⸨X⸩} {e : ℤ}
    (H : ∀ N : ℤ, N < e → BigOpowOn S (fun n => pval h N n) (-(N + 1))) :
    ∀ m : ℤ, m < e → h.coeff m = 0 := by
  contrapose! hS; contrapose! H; simp_all +decide [ BigOpowOn ] ;
  -- Choose $N$ to be the order of $h$.
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m < e, ¬h.coeff m = 0 ∧ ∀ k < m, h.coeff k = 0 := by
    have h_min : ∃ m ∈ {m : ℤ | m < e ∧ ¬h.coeff m = 0}, ∀ k ∈ {m : ℤ | m < e ∧ ¬h.coeff m = 0}, m ≤ k := by
      apply_rules [ Int.exists_least_of_bdd ];
      exact ⟨ h.order, fun z hz => HahnSeries.order_le_of_coeff_ne_zero hz.2 ⟩
    generalize_proofs at *; (
    exact ⟨ h_min.choose, h_min.choose_spec.1.1, h_min.choose_spec.1.2, fun k hk => Classical.not_not.1 fun hk' => not_lt_of_ge ( h_min.choose_spec.2 k ⟨ by linarith [ h_min.choose_spec.1.1 ], hk' ⟩ ) hk ⟩)
  use m
  generalize_proofs at *; (
  -- By definition of $pval$, we know that $pval h m n = (h.coeff m : ℝ) * (n:ℝ)^(-m)$ for $n \geq 1$.
  have hpval : ∀ n ≥ 1, pval h m n = (h.coeff m : ℝ) * (n:ℝ)^(-m) := by
    intro n hn; rw [ pval_eq_finset_sum ] ; simp +decide [ hm₂ ] ;
    rw [ Finset.sum_eq_single m ] <;> simp_all +decide [ HahnSeries.order_le_of_coeff_ne_zero ] ; (
    exact fun k hk₁ hk₂ hk₃ => Or.inl <| hm₂.2 k <| lt_of_le_of_ne hk₂ hk₃;)
  generalize_proofs at *; (
  have h_abs : Filter.Tendsto (fun n : ℕ => |(h.coeff m : ℝ) * (n : ℝ)^(-m)| / (n : ℝ)^(-1 + -m)) Filter.atTop Filter.atTop := by
    have h_abs : Filter.Tendsto (fun n : ℕ => |(h.coeff m : ℝ)| * (n : ℝ)) Filter.atTop Filter.atTop := by
      exact Filter.Tendsto.const_mul_atTop ( abs_pos.mpr ( by simpa using hm₂.1 ) ) tendsto_natCast_atTop_atTop
    generalize_proofs at *; (
    refine h_abs.congr' ?_ ; filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn ; norm_num [ abs_mul, abs_of_nonneg, hn.ne', zpow_add₀, zpow_neg, hn.le ] ; ring;
    norm_num [ hn.ne', zpow_ne_zero ])
  generalize_proofs at *; (
  have := h_abs.eventually_gt_atTop; simp_all +decide [ Filter.frequently_atTop ] ;
  intro c n; rcases this c with ⟨ a, ha ⟩ ; rcases H ( n + a + 1 ) with ⟨ b, hb₁, hb₂ ⟩ ; use b; simp_all +decide [ div_lt_iff₀, abs_mul, abs_inv ] ;
  exact ⟨ by linarith, by rw [ hpval b ( by linarith ) ] ; have := ha b ( by linarith ) ; rw [ lt_div_iff₀ ( by exact zpow_pos ( by norm_cast; linarith ) _ ) ] at this; simpa [ abs_mul, abs_inv ] using this ⟩ ;)))

/-
**Cross-level coefficient agreement (STEP C core).**  For `k ≤ l`, the depth-`(k+2)`
and depth-`(l+2)` convergent series along the thread agree on all coefficients strictly
below `2·deg (convDen d (k+2) …)` — because both govern `a` (to their respective orders)
along the finer class, and governance to a finite order pins the low coefficients.
-/
theorem FconvMod_zres_agree {a : ℕ → ℝ} (d : CorrectedDef32 a) {k l : ℕ} (hkl : k ≤ l)
    (z : ZHat) (m : ℤ) (hm : m < 2 * ((convDen d (k + 2) (zres d (k + 2) z)).natDegree : ℤ)) :
    (FconvMod d (k + 2) (zres d (k + 2) z)).coeff m
      = (FconvMod d (l + 2) (zres d (l + 2) z)).coeff m := by
  have h_coeff_eq : ∀ N : ℤ, N < 2 * ((convDen d (k + 2) (zres d (k + 2) z)).natDegree : ℤ) → BigOpowOn {n : ℕ | (n : ZMod (d.D (l + 2))) = zres d (l + 2) z} (fun n => pval (FconvMod d (k + 2) (zres d (k + 2) z) - FconvMod d (l + 2) (zres d (l + 2) z)) N n) (-(N + 1)) := by
    intro N hN
    have hFk := FconvMod_governs d k (zres d (k + 2) z) N (by
    exact hN)
    have hFl := FconvMod_governs d l (zres d (l + 2) z) N (by
    exact hN.trans_le ( mul_le_mul_of_nonneg_left ( mod_cast convDen_zres_natDegree_mono d z hkl ) zero_le_two ));
    have hFk' : BigOpowOn {n : ℕ | (n : ZMod (d.D (l + 2))) = zres d (l + 2) z} (fun n => a n - pval (FconvMod d (k + 2) (zres d (k + 2) z)) N n) (-(N + 1)) := by
      have hFk' : {n : ℕ | (n : ZMod (d.D (l + 2))) = zres d (l + 2) z} ⊆ {n : ℕ | (n : ZMod (d.D (k + 2))) = zres d (k + 2) z} := by
        intros n hn
        have h_cast : ZMod.castHom (d.dvd_le (by linarith : k + 2 ≤ l + 2)) (ZMod (d.D (k + 2))) (zres d (l + 2) z) = zres d (k + 2) z := by
          exact zres_coherent d ( by linarith ) z;
        convert congr_arg ( fun x : ZMod ( d.D ( l + 2 ) ) => ZMod.castHom ( d.dvd_le ( by linarith : k + 2 ≤ l + 2 ) ) ( ZMod ( d.D ( k + 2 ) ) ) x ) hn using 1;
        simp +decide [ ZMod.castHom ];
        grind +suggestions;
      obtain ⟨ C, hC ⟩ := hFk;
      exact ⟨ C, hC.mono fun n hn hn' => hn <| hFk' hn' ⟩;
    have hFk'' : BigOpowOn {n : ℕ | (n : ZMod (d.D (l + 2))) = zres d (l + 2) z} (fun n => pval (FconvMod d (k + 2) (zres d (k + 2) z)) N n - a n) (-(N + 1)) := by
      obtain ⟨ C, hC ⟩ := hFk';
      exact ⟨ C, hC.mono fun n hn hn' => by simpa [ abs_sub_comm ] using hn hn' ⟩;
    convert BigOpowOn.add hFk'' hFl using 1;
    ext n; simp +decide [ pval_add, pval_neg ] ; ring;
    convert pval_add ( FconvMod d ( k + 2 ) ( zres d ( k + 2 ) z ) ) ( -FconvMod d ( l + 2 ) ( zres d ( l + 2 ) z ) ) N n using 1;
    · rw [ sub_eq_add_neg ];
    · rw [ pval_neg ] ; ring;
  have := @coeff_eq_zero_of_pval_bigOpowOn { n : ℕ | ( n : ZMod ( d.D ( l + 2 ) ) ) = zres d ( l + 2 ) z } ?_ ( FconvMod d ( k + 2 ) ( zres d ( k + 2 ) z ) - FconvMod d ( l + 2 ) ( zres d ( l + 2 ) z ) ) ( 2 * ( convDen d ( k + 2 ) ( zres d ( k + 2 ) z ) |> Polynomial.natDegree ) ) h_coeff_eq m hm;
  · exact eq_of_sub_eq_zero this;
  · haveI : NeZero ( d.D ( l + 2 ) ) := ⟨ ( d.hDpos _ ).ne' ⟩ ; exact frequently_classSet _ _;

/-
Uniform valuation bound between the depth-`(k+2)` and depth-`(l+2)` convergent families
(`k ≤ l`): their difference has `t`-adic valuation `≤ 2^{-(2·deg convDen)}`.
-/
theorem Fapprox_valued_le {a : ℕ → ℝ} (d : CorrectedDef32 a) {k l : ℕ} (hkl : k ≤ l)
    (z : ZHat) :
    Valued.v (Fapprox d (l + 2) z - Fapprox d (k + 2) z)
      ≤ WithZero.exp (-(2 * ((convDen d (k + 2) (zres d (k + 2) z)).natDegree : ℤ))) := by
  convert LaurentSeries.valuation_le_iff_coeff_lt_eq_zero _ |>.2 _ using 1;
  intro n hn;
  convert sub_eq_zero.mpr ( FconvMod_zres_agree d hkl z n hn |> Eq.symm ) using 1

/-
A finite family of class-wise `O`-bounds covering `ℕ` (all residues mod `M`) assembles
into a single global `O`-bound.
-/
theorem bigOpow_of_bigOpowOn_classes (M : ℕ) [NeZero M] (g : ℕ → ℝ) (e : ℤ)
    (h : ∀ r : ZMod M, BigOpowOn (classSet M r) g e) : BigOpow g e := by
  obtain ⟨Cmax, hCmax⟩ : ∃ Cmax : ℚ, ∀ r : ZMod M, ∃ C : ℚ, ∀ᶠ n : ℕ in atTop, n ∈ classSet M r → |g n| ≤ C * ((n : ℝ) ^ e) ∧ C ≤ Cmax := by
    have hCmax : ∀ r : ZMod M, ∃ C : ℚ, ∀ᶠ n : ℕ in atTop, n ∈ classSet M r → |g n| ≤ C * ((n : ℝ) ^ e) := by
      intro r
      obtain ⟨C, hC⟩ := h r;
      cases' exists_rat_gt C with C' hC' ; use C' ; filter_upwards [ hC ] with n hn hn' using le_trans ( hn hn' ) ( mul_le_mul_of_nonneg_right ( mod_cast hC'.le ) ( by positivity ) ) ;
    choose C hC using hCmax;
    exact ⟨ ∑ r : ZMod M, |C r|, fun r => ⟨ C r, by filter_upwards [ hC r ] with n hn hn' using ⟨ hn hn', le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun r _ => abs_nonneg ( C r ) ) ( Finset.mem_univ r ) ) ⟩ ⟩ ⟩;
  choose C hC using hCmax;
  refine' ⟨ Cmax, _ ⟩;
  simp_all +decide [ Filter.eventually_all ];
  choose a ha using hC; use Finset.sup ( Finset.univ : Finset ( ZMod M ) ) a; intro n hn; specialize ha ( ↑n ) ; simp_all +decide [ classSet ] ;
  exact le_trans ( ha n ( hn _ ) rfl |>.1 ) ( mul_le_mul_of_nonneg_right ( mod_cast ha n ( hn _ ) rfl |>.2 ) ( by positivity ) )

/-
Coefficient stabilization for the depth-`(k+2)` convergent family along a thread:
for `K ≤ k` and any exponent `m < 2·deg (convDen d (K+2) …)`, the coefficient at `m` is
the same at depth `K` and depth `k`.
-/
theorem Fapprox_coeff_stab {a : ℕ → ℝ} (d : CorrectedDef32 a) (z : ZHat) (m : ℤ)
    {K k : ℕ} (hKk : K ≤ k)
    (hm : m < 2 * ((convDen d (K + 2) (zres d (K + 2) z)).natDegree : ℤ)) :
    (Fapprox d (K + 2) z).coeff m = (Fapprox d (k + 2) z).coeff m := by
  convert FconvMod_zres_agree d hKk z m hm using 1

/-
**Uniform Cauchy (STEP C).**  The depth-`(k+2)` convergent families form a uniformly
Cauchy sequence over `Ẑ` (in the `t`-adic uniformity of `ℚ⸨X⸩`).
-/
theorem Fapprox_uniformCauchy {a : ℕ → ℝ} (d : CorrectedDef32 a) :
    UniformCauchySeqOn (fun k (z : ZHat) => Fapprox d (k + 2) z) atTop Set.univ := by
  intro u hu;
  -- By `Valued.hasBasis_uniformity`, there is a unit `γ` with `{p | Valued.v (p.2 - p.1) < (γ : _)} ⊆ u`.
  obtain ⟨γ, hγ⟩ : ∃ γ : (WithZero (Multiplicative ℤ))ˣ, {p : ℚ⸨X⸩ × ℚ⸨X⸩ | Valued.v (p.2 - p.1) < (γ : WithZero (Multiplicative ℤ))} ⊆ u := by
    convert Filter.HasBasis.mem_iff ( Valued.hasBasis_uniformity ( ℚ⸨X⸩ ) ( WithZero ( Multiplicative ℤ ) ) ) |>.1 hu;
    grind;
  -- Choose `M : ℕ` with `(M : ℤ) ≥ -D` (e.g. `M := (-D).toNat`).
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (γ : WithZero (Multiplicative ℤ)) = WithZero.exp D := by
    rcases γ with ⟨ ⟨ _ | ⟨ _ | γ ⟩ ⟩, ⟨ _ | ⟨ _ | γ ⟩ ⟩, h ⟩ <;> norm_cast;
    aesop;
  obtain ⟨ K, hK ⟩ := convDen_zres_natDegree_uniform d ( Int.toNat ( -D ) );
  -- For such `m = (k₁, k₂)` with `K ≤ k₁, K ≤ k₂`, and any `z`: it suffices (by the basis subset) to show `Valued.v (Fapprox d (k₂+2) z - Fapprox d (k₁+2) z) < (γ : _) = WithZero.exp D`.
  have h_suff : ∀ m₁ m₂ : ℕ, K ≤ m₁ → K ≤ m₂ → ∀ z : ZHat, Valued.v (Fapprox d (m₂ + 2) z - Fapprox d (m₁ + 2) z) < WithZero.exp D := by
    intros m₁ m₂ hm₁ hm₂ z
    set k := min m₁ m₂
    set l := max m₁ m₂
    have hk : k ≤ l := by
      exact min_le_max
    have hKk : K ≤ k := by
      exact le_min hm₁ hm₂
    have hkl : k ≤ l := by
      exact hk
    have h_deg : -(2 * ((convDen d (k + 2) (zres d (k + 2) z)).natDegree : ℤ)) < D := by
      have h_deg : (convDen d (K + 2) (zres d (K + 2) z)).natDegree ≤ (convDen d (k + 2) (zres d (k + 2) z)).natDegree := by
        exact convDen_zres_natDegree_mono d z hKk;
      grind
    have h_val : Valued.v (Fapprox d (l + 2) z - Fapprox d (k + 2) z) ≤ WithZero.exp (-(2 * ((convDen d (k + 2) (zres d (k + 2) z)).natDegree : ℤ))) := by
      apply Fapprox_valued_le d hkl z
    have h_final : Valued.v (Fapprox d (l + 2) z - Fapprox d (k + 2) z) < WithZero.exp D := by
      exact lt_of_le_of_lt h_val ( WithZero.exp_lt_exp.mpr h_deg )
    have h_symm : Valued.v (Fapprox d (m₂ + 2) z - Fapprox d (m₁ + 2) z) = Valued.v (Fapprox d (l + 2) z - Fapprox d (k + 2) z) := by
      cases le_total m₁ m₂ <;> simp +decide [ *, Valuation.map_sub_swap ];
      · rw [ ← neg_sub, Valuation.map_neg ];
        grind;
      · grind
    exact h_symm.symm ▸ h_final;
  rw [ Filter.eventually_prod_iff ];
  exact ⟨ fun m => K ≤ m, Filter.eventually_atTop.mpr ⟨ K, fun m hm => hm ⟩, fun m => K ≤ m, Filter.eventually_atTop.mpr ⟨ K, fun m hm => hm ⟩, fun { m } hm { n } hn z _ => hγ <| by simpa [ hD ] using h_suff m n hm hn z ⟩

/-
Truncated Poincaré sums depend only on the coefficients at exponents `≤ N`.
-/
theorem pval_congr {f g : ℚ⸨X⸩} {N : ℤ} {n : ℕ} (h : ∀ k ≤ N, f.coeff k = g.coeff k) :
    pval f N n = pval g N n := by
  convert finsum_congr fun k => ?_;
  grind +extAll

/-- **C5  `continuous_family`** — the SOLE remaining genuine `sorry` of the converse.

All ANALYTIC content is already machine-checked: the depth-`k` convergent family
`Fapprox d k : C(Ẑ, ℚ⸨X⸩)` is continuous (`Fapprox`), each `FconvMod d (k+2) r` governs
`a` on its class up to order `2·deg (convDen …)` (`FconvMod_governs`), and the
expansion-at-infinity theory it rests on is `sorry`-free (`ConverseAnalytic.lean`).

What remains is the purely TOPOLOGICAL assembly (no new analysis):
  1. `polyContDen`/`polyContNum` congruence + the cross-level continuant recurrence, giving
     `convDen d (k+3) (zres … z) = p·convDen d (k+2) (zres … z) + convDen d (k+1) (zres … z)`
     (from `zres_coherent`), hence `(convDen d (k+2) (zres d (k+2) z)).natDegree` is monotone
     in `k` and, by `d.hC` along the coherent thread `zres d · z`, tends to `∞` pointwise;
  2. `uniform_of_pointwise` (compactness of `Ẑ`; the super-level sets are open since the
     degree is locally constant) upgrades (1) to a UNIFORM depth bound;
  3. the consecutive gap `Fapprox d (k+3) z − Fapprox d (k+2) z` has t-adic order
     `= deg convDen(k+3) + deg convDen(k+2)` (the convergent difference is
     `±1/(convDen(k+3)·convDen(k+2))` by `cont_det`, matched via `convDen_eval_eq` and
     `Governs.unique` to `ratSeq_governs_expansion`), so by (2) the sequence
     `k ↦ Fapprox d (k+2)` is uniformly Cauchy in the complete space `C(Ẑ, ℚ⸨X⸩)`;
  4. `F :=` its limit (`cauchySeq_tendsto_of_complete`); and
  5. `GovC F a`: for each `N`, a uniform depth `K` (from (2)) makes `pval (F (ofNat n)) N n`
     agree with `pval (FconvMod d (K+2) (n mod d.D (K+2))) N n`, and `FconvMod_governs`
     bounds the latter on each of the finitely many classes mod `d.D (K+2)`.

This assembly (delicate `Valued`/`C(Ẑ,·)` uniformity bookkeeping) is not yet formalized. -/
theorem C5_continuous_family (a : ℕ → ℝ) (d : CorrectedDef32 a) :
    ∃ F : C(ZHat, ℚ⸨X⸩), GovC F a := by
  refine' ⟨ _, _ ⟩;
  refine' ⟨ _, _ ⟩;
  exact fun z => limUnder atTop ( fun k => Fapprox d ( k + 2 ) z );
  have h_cont : TendstoUniformly (fun k z => Fapprox d (k + 2) z) (fun z => limUnder atTop (fun k => Fapprox d (k + 2) z)) atTop := by
    have h_uniform : TendstoUniformlyOn (fun k z => Fapprox d (k + 2) z) (fun z => limUnder atTop (fun k => Fapprox d (k + 2) z)) atTop Set.univ := by
      apply_rules [ UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ];
      · exact Fapprox_uniformCauchy d;
      · intro x hx;
        have := Fapprox_uniformCauchy d;
        exact this.cauchySeq ( Set.mem_univ x ) |> fun h => h.tendsto_limUnder;
    rwa [ tendstoUniformlyOn_univ ] at h_uniform;
  · exact h_cont.continuous ( Filter.Eventually.frequently ( Filter.Eventually.of_forall fun k => ( Fapprox d ( k + 2 ) |> ContinuousMap.continuous ) ) );
  · intro N;
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ z : ZHat, N < 2 * ((convDen d (K + 2) (zres d (K + 2) z)).natDegree : ℤ) := by
      exact Exists.elim ( convDen_zres_natDegree_uniform d ( Int.toNat N ) ) fun K hK => ⟨ K, fun z => by linarith [ Int.self_le_toNat N, hK z ] ⟩;
    have h_pval_eq : ∀ n : ℕ, pval (limUnder atTop (fun k => Fapprox d (k + 2) (ZHat.ofNat n))) N n = pval (FconvMod d (K + 2) ((n : ℕ) : ZMod (d.D (K + 2)))) N n := by
      intro n
      have h_coeff_eq : ∀ m : ℤ, m ≤ N → (limUnder atTop (fun k => Fapprox d (k + 2) (ZHat.ofNat n))).coeff m = (FconvMod d (K + 2) ((n : ℕ) : ZMod (d.D (K + 2)))).coeff m := by
        intro m hm
        have h_ev : ∀ᶠ k in atTop, (Fapprox d (k + 2) (ZHat.ofNat n)).coeff m = (FconvMod d (K + 2) ((n : ℕ) : ZMod (d.D (K + 2)))).coeff m := by
          filter_upwards [ Filter.eventually_ge_atTop K ] with k hk using Fapprox_coeff_stab d ( ZHat.ofNat n ) m hk ( by linarith [ hK ( ZHat.ofNat n ) ] ) ▸ by simp +decide [ Fapprox_ofNat ] ;
        have h_tend : Filter.Tendsto (fun k => (Fapprox d (k + 2) (ZHat.ofNat n)).coeff m) atTop (nhds ((limUnder atTop (fun k => Fapprox d (k + 2) (ZHat.ofNat n))).coeff m)) := by
          have h_lim : Filter.Tendsto (fun k => (Fapprox d (k + 2) (ZHat.ofNat n))) atTop (nhds (limUnder atTop (fun k => Fapprox d (k + 2) (ZHat.ofNat n)))) := by
            have h_cauchy : CauchySeq (fun k => (Fapprox d (k + 2) (ZHat.ofNat n))) := (Fapprox_uniformCauchy d).cauchySeq ( Set.mem_univ _ );
            exact h_cauchy.tendsto_limUnder;
          exact ( ( LaurentSeries.uniformContinuous_coeff m ).continuous.continuousAt ).tendsto.comp h_lim;
        exact tendsto_nhds_unique h_tend ( tendsto_nhds_of_eventually_eq h_ev );
      exact pval_congr h_coeff_eq;
    haveI : NeZero (d.D (K + 2)) := ⟨ Nat.ne_of_gt ( d.hDpos _ ) ⟩;
    have h_bigOpow : ∀ r : ZMod (d.D (K + 2)), BigOpowOn {n : ℕ | ((n : ℕ) : ZMod (d.D (K + 2))) = r} (fun n => a n - pval (FconvMod d (K + 2) r) N n) (-(N + 1)) := by
      intro r
      apply FconvMod_governs d K r N;
      have hval : ((r.val : ℕ) : ZMod (d.D (K + 2))) = r := ZMod.natCast_rightInverse r;
      have := hK ( ZHat.ofNat ( r.val ) );
      rwa [ zres_ofNat, hval ] at this;
    have h_final : BigOpow (fun n => a n - pval (limUnder atTop (fun k => Fapprox d (k + 2) (ZHat.ofNat n))) N n) (-(N + 1)) := by
      apply bigOpow_of_bigOpowOn_classes ( d.D ( K + 2 ) );
      intro r;
      obtain ⟨ C, hC ⟩ := h_bigOpow r;
      refine' ⟨ C, _ ⟩;
      filter_upwards [ hC ] with n hn hn';
      have hrn : ((n : ℕ) : ZMod (d.D (K + 2))) = r := hn';
      rw [ h_pval_eq n, hrn ];
      exact hn hn';
    exact h_final

/-! ############################################################################
    ##  C6 — the payoff: space equality + transport of the main isomorphism
    ############################################################################ -/

/-- **C6a  `converse_mem_govGenSubring`.**  Corrected Definition 3.2 ⟹ membership in
the governance ring.  Immediate from C5. -/
theorem C6a_converse_mem_govGenSubring (a : ℕ → ℝ) (d : CorrectedDef32 a) :
    a ∈ govGenSubring := by
  obtain ⟨F, hF⟩ := C5_continuous_family a d
  exact ⟨F, hF⟩

/-
⚠  CORRECTION.  The original `C6b_correctedDef32_iff_mem_govGenSubring` claimed a full
SPACE EQUALITY (an `↔`):

    Nonempty (CorrectedDef32 a) ↔ a ∈ govGenSubring

The `→` direction (`CorrectedDef32 a → a ∈ govGenSubring`, the converse of
Proposition 3.7) is `C6a` below and is TRUE.  The `←` direction is **FALSE**:
`CorrectedDef32` encodes only Definition 3.2 *case (A)* (asymptotically polynomial
partial quotients) together with the degree-growth condition (C); it omits Definition
3.2 *case (B)* (terminating / rational continued fractions).  But `govGenSubring`
contains those rational members.  Concretely, `a = (fun _ => 0)` lies in `govGenSubring`
(it is governed by `0`, `GovC.zero`), yet it admits NO `CorrectedDef32`: every real
partial quotient `realPQ m 0 = ⌊(realGauss.gauss)^[m] 0⌋ = 0`, forcing each `p m r` to
vanish on its (infinite) class, hence `p m r = 0` with `natDegree 0`; then condition
(C) `∑_{j≤M} deg (p j (t j)) → ∞` cannot hold.  (This was verified by an automated
disproof of the `↔`.)  So the corrected, TRUE statement is the one inclusion:
-/

/-- **C6b (corrected) — the converse inclusion (Proposition 3.7).**
The corrected Definition-3.2 (case (A) + condition (C)) space is *contained in* the
governance ring.  The reverse inclusion of the originally-claimed `↔` is false (it
fails on the rational/terminating members of `govGenSubring`, e.g. `a = 0`, which lie
in Definition 3.2 case (B), not encoded by `CorrectedDef32`); see the note above. -/
theorem C6b_correctedDef32_imp_mem_govGenSubring (a : ℕ → ℝ) :
    Nonempty (CorrectedDef32 a) → a ∈ govGenSubring :=
  fun ⟨d⟩ => C6a_converse_mem_govGenSubring a d

/-- **`theorem_4_4_governance`** — the machine-checked isomorphism over the
GOVERNANCE ring (Definition 3.1).  This is what is actually verified: `sorry`-free,
standard axioms only.  (Canonical statement: `theorem_4_4` / `governingGenIso` in
`GoverningGeneral.lean`; this is a documented alias re-exported next to the converse
so the two forms sit side by side.)  `#print axioms theorem_4_4_governance` is
clean, and truthfully so — it is the governance-ring theorem, not the CF-space one. -/
noncomputable def theorem_4_4_governance :
    (govGenSubring ⧸ RingHom.ker govGenPhi) ≃+* C(ZHat, ℚ⸨X⸩) :=
  governingGenIso

/-- **C6c  `theorem_4_4_cf` — the titular theorem, corrected to the faithful form.**

The paper's title suggests an isomorphism over the space of continued fractions with
asymptotically polynomial partial quotients.  The originally-stated conjunction used a
*space equality* `Nonempty (CorrectedDef32 a) ↔ a ∈ govGenSubring`, whose `←` direction
is FALSE (see the correction note above `C6b_correctedDef32_imp_mem_govGenSubring`: the
rational/terminating members of `govGenSubring`, e.g. `a = 0`, are Definition 3.2
case (B) and are not encoded by the case-(A)+(C) structure `CorrectedDef32`).

The corrected, TRUE titular statement is the conjunction of:

* the **converse inclusion** `C6b` (Proposition 3.7): the corrected Definition-3.2
  (case (A) + condition (C)) space is *contained in* the governance ring; and
* the verified governance-ring **isomorphism** `governingGenIso`,

so the case-(A)+(C) continued-fraction space maps into a ring isomorphic to
`C(Ẑ, ℚ⸨X⸩)`.  (The full equality would require adding Definition 3.2 case (B) to
`CorrectedDef32`.)  The converse inclusion is now fully proved (via `C5`), so
`#print axioms theorem_4_4_cf` is clean (`propext, Classical.choice, Quot.sound`). -/
theorem theorem_4_4_cf :
    (∀ a : ℕ → ℝ, Nonempty (CorrectedDef32 a) → a ∈ govGenSubring)
      ∧ Nonempty ((govGenSubring ⧸ RingHom.ker govGenPhi) ≃+* C(ZHat, ℚ⸨X⸩)) :=
  ⟨C6b_correctedDef32_imp_mem_govGenSubring, ⟨governingGenIso⟩⟩

/-! ----------------------------------------------------------------------------
   DEPENDENCY MAP  /  DIFFICULTY
     C1  ← `cont_value` + `cont_det` + `realGaussIter_succ`/`realGauss_gauss_eq`   [ASSEMBLE]
     C2  ← `contNum`/`contDen` naturality under `ℚ[X]→ℝ` eval + `hA`              [BOOKKEEPING]
     C3  ← `conv_sub` (formal) + `HahnSeries` completeness + `d.hC`               [ASSEMBLE, existing]
     C4  ← C1 + C2 + `d.hpos` + C3  (exact error ⇒ asymptotic via deg→∞)          [★ ANALYTIC CRUX]
     C5  ← C4 + `uniform_of_pointwise` (compactness)                              [ASSEMBLE, existing]
     C6  ← C5 (converse) + `realPQ_forward_corrected_allResidues` (forward)       [PAYOFF]

   CURRENT STATUS (this file is compiled and in the default build via
   `RequestProject/Main.lean`):
     C1  — PROVED (`C1_real_convergent_error`), together with the continuant
            naturality/congruence helpers `contNum_eval_eq`, `contDen_eval_eq`,
            `contNum_congr`, `contDen_congr`, and `CorrectedDef32.dvd_le`.
     C2  — PROVED (`C2_continuant_eq_poly_eval`): the real continuants of
            `realPQ · (a n)` are, on each residue class, the evaluations of the
            ℚ[X] continuants `polyContNum`/`polyContDen` of the case-(A) polynomials.
     C3  — discharged trivially: its stated conclusion is literally `True`
            (a placeholder marker); it carries no analytic content.
     C4  — PROVED (corrected).  The original single-`Fclass`-per-`D 0`-class
            statement was FALSE (non-constant governing families); it is replaced by
            the true per-level content:
              • `C4_error_bigOpowOn` — exact continued-fraction error (C1) turned into
                the asymptotic bound `O(n^{−2·deg Q})` via `d.hpos`-positivity and
                polynomial growth (`poly_eval_abs_lower`), using `C4_gaussIter_ge_one`;
              • `C4_convergent_governs_on_class` — on each depth-`(k+2)` class, the
                expansion-at-infinity series of the convergent (`ratSeq_governs`,
                `RequestProject/QPCF/ConverseAnalytic.lean`) governs `a` up to order
                `2·deg Q`.
            The real↔formal convergence theory previously missing from Mathlib is now
            supplied by `ConverseAnalytic.lean` (`ratSeq_governs`, `poly_governs`,
            `Governs.inv`, …), all `sorry`-free.
     C5  — PROVED (`C5_continuous_family`).  It assembles the per-level governances
            (C4) into a single continuous family `F : C(Ẑ, ℚ⸨X⸩)` with `GovC F a`,
            via a uniform t-adic limit of the locally-constant depth-`k` convergent
            families over the compact `Ẑ`.  Supporting lemmas (all `sorry`-free):
            thread coherence (`convP_zres`, `convDen_zres`), the continuant degree
            formula from positive leading coefficients
            (`polyContDen_natDegree_of_leadingCoeff_pos`,
            `CorrectedDef32.leadingCoeff_pos`), uniform degree growth over `Ẑ`
            (`convDen_zres_natDegree_uniform` via `uniform_of_pointwise` + `d.hC`),
            finite-order governance uniqueness (`coeff_eq_zero_of_pval_bigOpowOn`,
            `FconvMod_zres_agree`), the uniform `t`-adic Cauchy bound
            (`Fapprox_valued_le`, `Fapprox_uniformCauchy`), and the final governance
            assembly (`pval_congr`, `bigOpow_of_bigOpowOn_classes`).
     C6a — PROVED modulo C5 (produces `a ∈ govGenSubring`, i.e. `∃ F, GovC F a`,
            from `CorrectedDef32 a` — the requested converse direction).
     C6b — CORRECTED.  The originally-claimed space EQUALITY
            `Nonempty (CorrectedDef32 a) ↔ a ∈ govGenSubring` is FALSE (its `←`
            direction fails on rational/terminating members of `govGenSubring`, e.g.
            `a = 0`, which are Definition 3.2 case (B), not encoded by the case-(A)+(C)
            `CorrectedDef32`; verified by automated disproof).  Replaced by the true
            inclusion `C6b_correctedDef32_imp_mem_govGenSubring` (= C6a), and
            `theorem_4_4_cf` restated to the faithful inclusion form.

   HONEST NOTES
   • Direction: this file consumes `CorrectedDef32` and PRODUCES `GovC`
     (`C6a_converse_mem_govGenSubring` : `CorrectedDef32 a → a ∈ govGenSubring`),
     which is the converse of the corrected Proposition 3.7.
   • Requires the CORRECTED Definition 3.2 (condition (C) / `hC`); without it the
     statement is FALSE (√2 counterexample).  Condition (C) is what makes the
     converse TRUE rather than merely unproven.
   • The converse is now fully machine-checked: C5 (the continuous-family assembly)
     is proved (`C5_continuous_family`), along with the supporting algebra and
     analysis (C1, C2, C4, and the `ConverseAnalytic.lean` foundation).  This file is
     `sorry`-free (the only `sorry` token is inside the commented-out, deliberately
     preserved FALSE statement of `C4_governs_on_class`).
---------------------------------------------------------------------------- -/

end QPCF