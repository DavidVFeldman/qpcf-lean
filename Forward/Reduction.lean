import Mathlib
import RequestProject.QPCF.GoverningGeneral
import RequestProject.QPCF.Profinite
import Forward.Crux

/-!
# Lemma 2.1 — uniform finite-order local constancy of a continuous family

A continuous family `F : C(Ẑ, ℚ⸨X⸩)` is, to every finite order `K`, locally constant
on the residue classes of a uniform modulus `D_K = M!`.  This is compactness
bookkeeping over `ZHat.exists_proj_subset` / `ZHat.proj_mono` (the clopen cylinder
neighbourhood basis) and `coeff_fiber_mem_nhds` (continuity of coefficient extraction),
plus `order_uniform_bound` to handle the infinitely many negative orders at once.

See `forward_general_family.tex`, §2 (Lemma 2.1).
-/

namespace QPCF

set_option autoImplicit false

open Filter Topology
open scoped BigOperators
open scoped LaurentSeries

/-
**Uniform local constancy of a single coefficient.**  For a continuous family `F`
and a fixed exponent `k`, there is a level `M` such that the `k`-th coefficient of
`F y` depends only on the level-`M` projection of `y` (i.e. it is constant on each
level-`M` cylinder).  Compactness + the clopen cylinder basis.
-/
theorem coeff_uniform_level (F : C(ZHat, ℚ⸨X⸩)) (k : ℤ) :
    ∃ M : ℕ, ∀ y y' : ZHat, ZHat.proj M y = ZHat.proj M y' →
      (F y).coeff k = (F y').coeff k := by
  have h_compact : ∀ r : ZHat, ∃ M : ℕ, ∀ y : ZHat, ZHat.proj M y = ZHat.proj M r → (F y).coeff k = (F r).coeff k := by
    intro r;
    have := @QPCF.coeff_fiber_mem_nhds F k r;
    rcases QPCF.ZHat.exists_proj_subset r this with ⟨ M, hM ⟩ ; exact ⟨ M, fun y hy => hM hy ⟩ ;
  choose M hM using h_compact;
  obtain ⟨s, hs⟩ : ∃ s : Finset ZHat, ∀ y : ZHat, ∃ r ∈ s, ZHat.proj (M r) y = ZHat.proj (M r) r := by
    have h_compact : ∀ r : ZHat, ∃ U : Set ZHat, IsOpen U ∧ r ∈ U ∧ ∀ y ∈ U, ZHat.proj (M r) y = ZHat.proj (M r) r := by
      intro r;
      have := ZHat.cylinder_mem_nhds r ( M r );
      exact Exists.imp ( by tauto ) ( mem_nhds_iff.mp this );
    choose U hU₁ hU₂ hU₃ using h_compact;
    have := ( isCompact_univ.elim_finite_subcover U fun r => hU₁ r );
    exact Exists.elim ( this fun x _ => Set.mem_iUnion_of_mem x ( hU₂ x ) ) fun t ht => ⟨ t, fun y => by rcases Set.mem_iUnion₂.mp ( ht ( Set.mem_univ y ) ) with ⟨ r, hr, hy ⟩ ; exact ⟨ r, hr, hU₃ r y hy ⟩ ⟩;
  use s.sup M;
  intro y y' hy;
  obtain ⟨ r, hr, hr' ⟩ := hs y;
  have hr'' : ZHat.proj (M r) y' = ZHat.proj (M r) y := by
    rw [ ← ZHat.proj_mono y ( show M r ≤ s.sup M from Finset.le_sup ( f := M ) hr ), ← ZHat.proj_mono y' ( show M r ≤ s.sup M from Finset.le_sup ( f := M ) hr ), hy ];
  grind

/-
**Uniform local constancy over a finite range of coefficients.**  A single level
`M` works simultaneously for all exponents `k` in a finite window `[Lb, K]`.
-/
theorem coeff_uniform_level_range (F : C(ZHat, ℚ⸨X⸩)) (Lb K : ℤ) :
    ∃ M : ℕ, ∀ (k : ℤ), Lb ≤ k → k ≤ K → ∀ y y' : ZHat,
      ZHat.proj M y = ZHat.proj M y' → (F y).coeff k = (F y').coeff k := by
  have h_coeff_uniform_level : ∀ k ∈ Finset.Icc Lb K, ∃ M_k : ℕ, ∀ y y' : ZHat, ZHat.proj M_k y = ZHat.proj M_k y' → (F y).coeff k = (F y').coeff k := by
    exact fun k hk => coeff_uniform_level F k;
  choose! M hM using h_coeff_uniform_level;
  use Finset.sup (Finset.Icc Lb K) M + 1; intro k hk₁ hk₂ y y' hy; specialize hM k (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩) y y'; simp_all +decide ;
  have := ZHat.proj_mono y ( show M k ≤ ( Finset.Icc Lb K ).sup M + 1 from Nat.le_succ_of_le ( Finset.le_sup ( f := M ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ; have := ZHat.proj_mono y' ( show M k ≤ ( Finset.Icc Lb K ).sup M + 1 from Nat.le_succ_of_le ( Finset.le_sup ( f := M ) ( Finset.mem_Icc.mpr ⟨ hk₁, hk₂ ⟩ ) ) ) ; aesop;

/-
**Lemma 2.1 (uniform finite-order local constancy).**  For a continuous family `F`
and an order `K : ℤ`, there is a modulus `D ≥ 1` (a factorial `M!`) and, for each
residue `r < D`, a series `L r := F (ofNat r)`, such that on the class `n ≡ r (mod D)`
the sampled series `F (ofNat n)` agrees with `L r` in every coefficient of order `≤ K`.

We package the residue-indexed series as `L : ℕ → ℚ⸨X⸩` with `L r` meaningful for
`r < D`; the statement uses `L (n % D)`, so no separate `ZMod` indexing is needed.
-/
theorem finite_order_local_constancy (F : C(ZHat, ℚ⸨X⸩)) (K : ℤ) :
    ∃ (D : ℕ), 1 ≤ D ∧ ∃ (L : ℕ → ℚ⸨X⸩),
      (∀ r : ℕ, L r = F (ZHat.ofNat r)) ∧
      ∀ (n : ℕ) (k : ℤ), k ≤ K →
        (F (ZHat.ofNat n)).coeff k = (L (n % D)).coeff k := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ (k : ℤ), (k ≤ K → ∀ y y' : ZHat, (ZHat.proj M y = ZHat.proj M y' → (F y).coeff k = (F y').coeff k)) := by
    obtain ⟨ L, hL ⟩ := QPCF.order_uniform_bound F;
    obtain ⟨ M, hM ⟩ := QPCF.coeff_uniform_level_range F ( Min.min L ( Min.min K ( -1 ) ) ) K;
    exact ⟨ M, fun k hk y y' hy => if hk' : k < L then by rw [ hL y k hk', hL y' k hk' ] else hM k ( by omega ) hk y y' hy ⟩;
  refine' ⟨ Nat.factorial M, Nat.factorial_pos _, _, fun _ => rfl, _ ⟩;
  intro n k hk; specialize hM k hk ( ZHat.ofNat n ) ( ZHat.ofNat ( n % M.factorial ) ) ; simp_all +decide ;
  convert hM _;
  erw [ ZMod.natCast_eq_natCast_iff ];
  norm_num [ Nat.ModEq ]

end QPCF