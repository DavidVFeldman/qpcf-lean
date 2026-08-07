import Mathlib
import RequestProject.QPCF.Governing
import RequestProject.QPCF.GoverningIso

/-!
# The governing-family isomorphism, residue-class case (Theorems 4.4 / 9.9)

This file generalizes `RequestProject.QPCF.GoverningIso` from a *constant* governing
Laurent series to a **residue-class-dependent family** of period `M`: an element of
`ZMod M → Q((t))`.  Such a family is exactly a locally constant function on the profinite
completion `Ẑ` that factors through `Z/MZ`, so this is the level-`M` piece of the paper's
target ring `C(Ẑ, Q((t)))` (Section 4.1); the full ring is the colimit over `M` of these.

Main definitions and results (all sorry-free, standard axioms only):

* `BigOpowOn`, `GovernsOn` — the `O`-relation and Poincaré governance *along a residue
  class* (a subset `S ⊆ ℕ`), obtained by guarding the constant-case definitions.
* `GovByMod M L a` — `(a_n)` is governed by the period-`M` family `L : ZMod M → Q((t))`:
  along each class `n ≡ r (mod M)`, `(a_n)` is governed by `L r` (Definition 3.1/3.2).
* Closure under the ring operations, uniqueness of the family (`govByMod_unique`),
  realizability (`GovByMod.exists`, Lemma 6.5), and compatibility with `∼`.
* `govModSubring`, `govModPhi : S^(M) →+* (ZMod M → Q((t)))`, `govModPhi_surjective`,
  `govModPhi_eq_iff_asymEquiv`.
* **`governingModIso : (S^(M) ⧸ ker Φ) ≅+* (ZMod M → Q((t)))`** — the induced ring
  isomorphism `S^(M)/∼ ≅ (ZMod M → Q((t)))`, the residue-class case of Theorems 4.4 / 1.3.
-/

namespace QPCF

open HahnSeries Filter Topology
open scoped LaurentSeries

/-! ## The `O`-relation and governance along a residue class -/

/-- `BigOpowOn S g e`: `g n = O(n^e)` as `n → ∞` *restricted to `n ∈ S`*. -/
def BigOpowOn (S : Set ℕ) (g : ℕ → ℝ) (e : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |g n| ≤ C * (n : ℝ) ^ e

/-- An unrestricted `O`-bound restricts to any subset. -/
theorem BigOpow.toOn (S : Set ℕ) {g : ℕ → ℝ} {e : ℤ} (h : BigOpow g e) :
    BigOpowOn S g e := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn _ => hn⟩

theorem BigOpowOn.mono {S : Set ℕ} {g : ℕ → ℝ} {e e' : ℤ}
    (h : BigOpowOn S g e) (hee : e ≤ e') : BigOpowOn S g e' := by
  obtain ⟨ C, hC ⟩ := h;
  obtain ⟨ D, hD ⟩ := exists_nat_ge ( Max.max C 1 );
  use D;
  filter_upwards [ hC, Filter.eventually_ge_atTop 1 ] with n hn hn' hn'';
  refine' le_trans ( hn hn'' ) _;
  exact mul_le_mul ( le_trans ( le_max_left _ _ ) hD ) ( by exact zpow_le_zpow_right₀ ( mod_cast hn' ) hee ) ( by positivity ) ( by exact_mod_cast Nat.cast_nonneg _ )

theorem BigOpowOn.add {S : Set ℕ} {g h : ℕ → ℝ} {e : ℤ}
    (hg : BigOpowOn S g e) (hh : BigOpowOn S h e) :
    BigOpowOn S (fun n => g n + h n) e := by
  rcases hg with ⟨ C₁, hC₁ ⟩ ; rcases hh with ⟨ C₂, hC₂ ⟩ ; refine' ⟨ C₁ + C₂, _ ⟩ ; filter_upwards [ hC₁, hC₂ ] with n hn₁ hn₂ ; intro hn ; simp_all +decide [ abs_le ];
  constructor <;> linarith

theorem BigOpowOn.mul {S : Set ℕ} {g h : ℕ → ℝ} {e₁ e₂ : ℤ}
    (hg : BigOpowOn S g e₁) (hh : BigOpowOn S h e₂) :
    BigOpowOn S (fun n => g n * h n) (e₁ + e₂) := by
  obtain ⟨ C₁, hC₁ ⟩ := hg; obtain ⟨ C₂, hC₂ ⟩ := hh; use C₁ * C₂; filter_upwards [ hC₁, hC₂, Filter.eventually_gt_atTop 0 ] with n hn₁ hn₂ hn₃; simp_all +decide [ mul_assoc, mul_left_comm, mul_comm, zpow_add₀, ne_of_gt hn₃ ] ;
  intro hn; convert mul_le_mul ( hn₁ hn ) ( hn₂ hn ) ( by positivity ) ( by exact le_trans ( by positivity ) ( hn₁ hn ) ) using 1 ; ring;

/-- **Poincaré governance along a class `S`.** -/
def GovernsOn (S : Set ℕ) (f : ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℤ, BigOpowOn S (fun n => a n - pval f N n) (-(N + 1))

/-- Global governance restricts to any class. -/
theorem Governs.toOn (S : Set ℕ) {f : ℚ⸨X⸩} {a : ℕ → ℝ} (h : Governs f a) :
    GovernsOn S f a := fun N => (h N).toOn S

/-
`GovernsOn` depends only on the values of the sequence on the class.
-/
theorem GovernsOn.congr_seq {S : Set ℕ} {f : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (h : GovernsOn S f a) (hab : ∀ n ∈ S, a n = b n) : GovernsOn S f b := by
  intro N;
  obtain ⟨ C, hC ⟩ := h N;
  exact ⟨ C, by filter_upwards [ hC ] with n hn hn' using by simpa only [ hab n hn' ] using hn hn' ⟩

theorem GovernsOn.add {S : Set ℕ} {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovernsOn S f a) (hg : GovernsOn S g b) :
    GovernsOn S (f + g) (fun n => a n + b n) := by
  intro N;
  convert BigOpowOn.add ( hf N ) ( hg N ) using 1;
  ext n; rw [ pval_add ] ; ring;

theorem GovernsOn.mul {S : Set ℕ} {f g : ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovernsOn S f a) (hg : GovernsOn S g b) :
    GovernsOn S (f * g) (fun n => a n * b n) := by
  intro N
  set M' := (Int.natAbs N) + (Int.natAbs f.order) + (Int.natAbs g.order) + 1 with hM';
  convert BigOpowOn.add ( BigOpowOn.add ( BigOpowOn.add ( pval_mul_sub_bigOpow f g N M' _ _ _ |> BigOpow.toOn S ) ( BigOpowOn.mono ( BigOpowOn.mul ( pval_bigOpow f M' |> BigOpow.toOn S ) ( hg M' ) ) _ ) ) ( BigOpowOn.mono ( BigOpowOn.mul ( hf M' ) ( pval_bigOpow g M' |> BigOpow.toOn S ) ) _ ) ) ( BigOpowOn.mono ( BigOpowOn.mul ( hf M' ) ( hg M' ) ) _ ) using 1;
  grind;
  all_goals omega;

theorem GovernsOn.neg {S : Set ℕ} {f : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovernsOn S f a) :
    GovernsOn S (-f) (fun n => - a n) := by
  intro N
  obtain ⟨ C, hC ⟩ := hf N;
  use C;
  filter_upwards [ hC ] with n hn hn' using by rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp ( hn hn' ), show pval ( -f ) N n = -pval f N n from pval_neg f N n ] ;

/-
**Uniqueness of the governing series along an infinite class.**  If the class `S`
contains arbitrarily large integers, the series governing a sequence along `S` is
unique.
-/
theorem GovernsOn.unique {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S)
    {f g : ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovernsOn S f a) (hg : GovernsOn S g a) : f = g := by
  -- By definition of `GovernsOn`, we have that `GovernsOn S (f - g) (fun _ => 0)`.
  have h_diff : GovernsOn S (f - g) (fun _ => 0) := by
    convert GovernsOn.add hf ( GovernsOn.neg hg ) using 1 ; ext ; norm_num ; ring;
    norm_num;
  by_contra h_nonzero;
  have h_coeff_nonzero : (f - g).coeff (f - g).order ≠ 0 := by
    grind +suggestions
  have h_order : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |(f - g).coeff (f - g).order * (n : ℝ) ^ (-(f - g).order)| ≤ C * (n : ℝ) ^ (-( (f - g).order + 1 )) := by
    obtain ⟨ C, hC ⟩ := h_diff ( f - g |> order );
    use C; filter_upwards [ hC ] with n hn hnS; simp_all +decide [ pval_eq_finset_sum ] ;
  have h_contradiction : ∃ C : ℝ, ∀ᶠ n in atTop, n ∈ S → |(f - g).coeff (f - g).order| * (n : ℝ) ≤ C := by
    obtain ⟨ C, hC ⟩ := h_order; use C; filter_upwards [ hC, Filter.eventually_gt_atTop 0 ] with n hn hn'; intro hn''; specialize hn hn''; simp_all +decide [ abs_mul, abs_of_nonneg ] ;
    convert mul_le_mul_of_nonneg_right hn ( show ( 0 : ℝ ) ≤ n ^ ( order ( f - g ) + 1 ) by positivity ) using 1 ; ring;
    · rw [ mul_assoc, ← zpow_neg, ← zpow_add₀ ( by positivity ) ] ; norm_num;
    · rw [ mul_assoc, ← zpow_add₀ ( by positivity ) ] ; ring ; norm_num [ hn'.ne' ];
  obtain ⟨ C, hC ⟩ := h_contradiction; simp_all +decide [ Filter.frequently_atTop ] ;
  obtain ⟨ a, ha ⟩ := hC; rcases hS ( a + ⌈C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)|⌉₊ + 1 ) with ⟨ b, hb₁, hb₂ ⟩ ; have := ha b ( by linarith ) hb₂ ; norm_num at this;
  nlinarith [ Nat.le_ceil ( C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)| ), show ( b : ℝ ) ≥ a + ⌈C / |(f.coeff (order (f - g)) - g.coeff (order (f - g)) : ℝ)|⌉₊ + 1 by exact_mod_cast hb₁, abs_pos.mpr ( show ( f.coeff ( order ( f - g ) ) - g.coeff ( order ( f - g ) ) : ℝ ) ≠ 0 by simpa [ sub_eq_iff_eq_add ] using h_coeff_nonzero ), mul_div_cancel₀ C ( ne_of_gt ( abs_pos.mpr ( show ( f.coeff ( order ( f - g ) ) - g.coeff ( order ( f - g ) ) : ℝ ) ≠ 0 by simpa [ sub_eq_iff_eq_add ] using h_coeff_nonzero ) ) ) ]

/-! ## Period-`M` governing families -/

variable (M : ℕ) [NeZero M]

/-- The residue class `{n : ℕ | n ≡ r (mod M)}`. -/
def classSet (r : ZMod M) : Set ℕ := {n | (↑n : ZMod M) = r}

/-
Each residue class contains arbitrarily large integers.
-/
theorem frequently_classSet (r : ZMod M) : ∃ᶠ n in atTop, n ∈ classSet M r := by
  -- For each $K$, choose $n = r.val + M * K$. Then $n \geq K$ and $n \equiv r \pmod{M}$.
  have h_exists_n : ∀ K : ℕ, ∃ n ≥ K, (n : ZMod M) = r := by
    intro K
    refine ⟨r.val + M * (K + 1), ?_, ?_⟩
    · nlinarith [ NeZero.pos M ]
    · simp
  exact Filter.frequently_atTop.mpr fun K => by obtain ⟨ n, hn₁, hn₂ ⟩ := h_exists_n K; exact ⟨ n, hn₁, hn₂ ⟩ ;

/-- **Governance by a period-`M` family (Definition 3.1/3.2).**  Along each residue class
`n ≡ r (mod M)`, the sequence is governed by `L r`. -/
def GovByMod (L : ZMod M → ℚ⸨X⸩) (a : ℕ → ℝ) : Prop :=
  ∀ r : ZMod M, GovernsOn (classSet M r) (L r) a

omit [NeZero M] in
theorem GovByMod.zero : GovByMod M (fun _ => 0) (fun _ => 0) := by
  intro r;
  convert Governs.toOn ( classSet M r ) _;
  convert Governs.zero

omit [NeZero M] in
theorem GovByMod.one : GovByMod M (fun _ => 1) (fun _ => 1) := by
  intro r;
  convert ( Governs.one ).toOn ( classSet M r ) using 1

omit [NeZero M] in
theorem GovByMod.add {L L' : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' b) :
    GovByMod M (fun r => L r + L' r) (fun n => a n + b n) := by
  intro r
  apply GovernsOn.add (hf r) (hg r)

omit [NeZero M] in
theorem GovByMod.mul {L L' : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' b) :
    GovByMod M (fun r => L r * L' r) (fun n => a n * b n) := by
  exact fun r => GovernsOn.mul ( hf r ) ( hg r )

omit [NeZero M] in
theorem GovByMod.neg {L : ZMod M → ℚ⸨X⸩} {a : ℕ → ℝ} (hf : GovByMod M L a) :
    GovByMod M (fun r => - L r) (fun n => - a n) := by
  intro r;
  convert GovernsOn.neg ( hf r ) using 1

/-
**Uniqueness of the governing family.**
-/
theorem govByMod_unique {L L' : ZMod M → ℚ⸨X⸩} {a : ℕ → ℝ}
    (hf : GovByMod M L a) (hg : GovByMod M L' a) : L = L' := by
  funext r;
  apply GovernsOn.unique (frequently_classSet M r) (hf r) (hg r)

/-
**Compatibility with `∼`.**  Two sequences governed by the same period-`M` family are
asymptotically equivalent, and conversely.
-/
theorem GovByMod.asymEquiv_of_eq {L : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : GovByMod M L a) (hb : GovByMod M L b) : AsymEquiv a b := by
  convert Classical.not_not.1 _;
  intro h_neg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ¬BigOpow (fun n => a n - b n) (-k) := by
    convert Classical.not_forall.1 ( negligible_iff_bigOpow.not.mp h_neg ) using 1;
  -- For each r : ZMod M, there exist constants C_r such that for almost all n in classSet M r, |a n - b n| ≤ C_r * n^(-k).
  have h_const_r : ∀ r : ZMod M, ∃ C_r : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |a n - b n| ≤ C_r * (n : ℝ) ^ (-k) := by
    intro r
    obtain ⟨C_r, hC_r⟩ : ∃ C_r : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |a n - pval (L r) (k - 1) n| ≤ C_r * (n : ℝ) ^ (-(k - 1 + 1)) := by
      exact ha r ( k - 1 )
    obtain ⟨C_r', hC_r'⟩ : ∃ C_r' : ℝ, ∀ᶠ n in atTop, n ∈ classSet M r → |b n - pval (L r) (k - 1) n| ≤ C_r' * (n : ℝ) ^ (-(k - 1 + 1)) := by
      exact hb r ( k - 1 )
    use C_r + C_r';
    filter_upwards [ hC_r, hC_r' ] with n hn hn' hn'' using by rw [ add_mul ] ; exact abs_le.mpr ⟨ by ring_nf at *; linarith [ abs_le.mp ( hn hn'' ), abs_le.mp ( hn' hn'' ) ], by ring_nf at *; linarith [ abs_le.mp ( hn hn'' ), abs_le.mp ( hn' hn'' ) ] ⟩ ;
  choose C_r hC_r using h_const_r;
  refine' hk ⟨ Finset.univ.sup' Finset.univ_nonempty fun r => |C_r r|, _ ⟩;
  filter_upwards [ Filter.eventually_ge_atTop 1, Filter.eventually_all.mpr fun r => hC_r r ] with n hn hn' using le_trans ( hn' _ <| by aesop ) <| mul_le_mul_of_nonneg_right ( le_trans ( le_abs_self _ ) <| Finset.le_sup' ( fun r => |C_r r| ) <| Finset.mem_univ _ ) <| by positivity;

omit [NeZero M] in
theorem GovByMod.congr {L : ZMod M → ℚ⸨X⸩} {a b : ℕ → ℝ}
    (ha : GovByMod M L a) (hab : AsymEquiv a b) : GovByMod M L b := by
  intro r N; specialize ha r N; exact (by
  obtain ⟨ C, hC ⟩ := ha; obtain ⟨ D, hD ⟩ := negligible_iff_bigOpow.mp hab ( N + 1 ) ; use C + D; filter_upwards [ hC, hD ] with n hn hn' ; simp_all +decide [ sub_eq_add_neg ] ;
  intro hn''; rw [ add_mul ] ; exact abs_le.mpr ⟨ by linarith [ abs_le.mp ( hn hn'' ), abs_le.mp hn' ], by linarith [ abs_le.mp ( hn hn'' ), abs_le.mp hn' ] ⟩ ;);

/-
**Realizability (Lemma 6.5).**  Every period-`M` family governs some real sequence,
namely `n ↦ borelSeq (L ↑n) n`.
-/
omit [NeZero M] in
theorem GovByMod.exists (L : ZMod M → ℚ⸨X⸩) : ∃ a : ℕ → ℝ, GovByMod M L a := by
  -- Let's choose any $a$ such that $a \equiv L r \pmod{M}$ for each $r \in \mathbb{Z}/M\mathbb{Z}$.
  use fun n => borelSeq (L (n : ZMod M)) n;
  intro r; exact (Governs.toOn (classSet M r) (governs_borelSeq (L r))).congr_seq (fun n hn => by simp [hn.symm])

/-! ## The isomorphism -/

/-- **The period-`M` sequence space `S^(M)`.** -/
noncomputable def govModSubring : Subring (ℕ → ℝ) where
  carrier := {a | ∃ L : ZMod M → ℚ⸨X⸩, GovByMod M L a}
  zero_mem' := ⟨fun _ => 0, GovByMod.zero M⟩
  one_mem' := ⟨fun _ => 1, GovByMod.one M⟩
  add_mem' := fun {_ _} ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨fun r => L r + L' r, GovByMod.add M hL hL'⟩
  mul_mem' := fun {_ _} ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨fun r => L r * L' r, GovByMod.mul M hL hL'⟩
  neg_mem' := fun {_} ⟨L, hL⟩ => ⟨fun r => - L r, GovByMod.neg M hL⟩

/-- The period-`M` family governing a member of `S^(M)` (chosen; unique). -/
noncomputable def govModFamily (x : govModSubring M) : ZMod M → ℚ⸨X⸩ :=
  Classical.choose x.2

omit [NeZero M] in
theorem govModFamily_spec (x : govModSubring M) : GovByMod M (govModFamily M x) x.1 :=
  Classical.choose_spec x.2

theorem govModFamily_eq_iff {x : govModSubring M} {L : ZMod M → ℚ⸨X⸩} :
    govModFamily M x = L ↔ GovByMod M L x.1 := by
  constructor
  · rintro rfl; exact govModFamily_spec M x
  · intro h; exact govByMod_unique M (govModFamily_spec M x) h

/-- **The governing-family map `Φ` (Definition 3.8, residue-class case).** -/
noncomputable def govModPhi : govModSubring M →+* (ZMod M → ℚ⸨X⸩) where
  toFun := govModFamily M
  map_one' := govModFamily_eq_iff M |>.mpr (GovByMod.one M)
  map_zero' := govModFamily_eq_iff M |>.mpr (GovByMod.zero M)
  map_add' x y :=
    govModFamily_eq_iff M |>.mpr (GovByMod.add M (govModFamily_spec M x) (govModFamily_spec M y))
  map_mul' x y :=
    govModFamily_eq_iff M |>.mpr (GovByMod.mul M (govModFamily_spec M x) (govModFamily_spec M y))

@[simp] theorem govModPhi_apply (x : govModSubring M) : govModPhi M x = govModFamily M x := rfl

/-- **Realizability / surjectivity (Lemma 6.5).** -/
theorem govModPhi_surjective : Function.Surjective (govModPhi M) := by
  intro L
  obtain ⟨a, ha⟩ := GovByMod.exists M L
  exact ⟨⟨a, ⟨L, ha⟩⟩, govModFamily_eq_iff M |>.mpr ha⟩

/-- **The kernel of `Φ` is asymptotic equivalence.** -/
theorem govModPhi_eq_iff_asymEquiv (x y : govModSubring M) :
    govModPhi M x = govModPhi M y ↔ AsymEquiv x.1 y.1 := by
  constructor
  · intro h
    simp only [govModPhi_apply] at h
    have hx := govModFamily_spec M x
    have hy := govModFamily_spec M y
    rw [h] at hx
    exact GovByMod.asymEquiv_of_eq M hx hy
  · intro h
    simp only [govModPhi_apply]
    have hx := govModFamily_spec M x
    have hxy : GovByMod M (govModFamily M x) y.1 := GovByMod.congr M hx h
    exact govByMod_unique M hxy (govModFamily_spec M y)

/-- **The residue-class governing isomorphism (residue-class case of Theorems 4.4 / 9.9).**
The ring `S^(M)/∼` is isomorphic to `ZMod M → Q((t))`. -/
noncomputable def governingModIso :
    (govModSubring M ⧸ RingHom.ker (govModPhi M)) ≃+* (ZMod M → ℚ⸨X⸩) :=
  RingHom.quotientKerEquivOfSurjective (govModPhi_surjective M)

end QPCF