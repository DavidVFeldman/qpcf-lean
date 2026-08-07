import Mathlib
import RequestProject.QPCF.FieldLaurentGauss
import RequestProject.QPCF.ContinuousMapGauss
import RequestProject.QPCF.Example95
import RequestProject.QPCF.GaussTransport
import RequestProject.QPCF.Profinite
import RequestProject.QPCF.GoverningGeneral

/-!
# The asymptotic sequence ring `S/∼` as a Gauss structure (Example 9.6)

The paper's Example 9.6 records that the asymptotic sequence ring `S/∼` carries a Gauss
structure, and Theorem 9.9 states that the governing family map `Φ` is an **isomorphism of
Gauss structures** `S/∼ ≅ C(Ẑ, Q((t)))`.

Here we make this precise using the main ring isomorphism `governingGenIso`
(`(S ⧸ ker Φ) ≃+* C(Ẑ, Q((t)))`, from `RequestProject.QPCF.GoverningGeneral`) and the
pointwise Gauss structure on `C(Ẑ, Q((t)))` (Example 9.5).

* `czHatGaussProfinite` — the pointwise Gauss structure on `C(Ẑ, Q((t)))` (with `Ẑ` the
  profinite model of `RequestProject.QPCF.Profinite`), integer subring `C(Ẑ, Q[t⁻¹])`,
  floor applied pointwise.  (This is Example 9.5 over the profinite model of `Ẑ` used by
  the main isomorphism.)
* `asymSeqGauss` — **Example 9.6**: the Gauss structure on `S/∼` obtained by transporting
  `czHatGaussProfinite` across `governingGenIso`.
* `governingGaussIso` — **Theorem 9.9**: the governing family map is an isomorphism in the
  category `Gauss` between `asymSeqGauss` (`S/∼`) and `czHatGaussProfinite`
  (`C(Ẑ, Q((t)))`).  In particular it intertwines the floors and Gauss maps
  (`GaussIso.map_floor`, `GaussIso.map_gauss`).
-/

namespace QPCF

open GaussStructure
open scoped LaurentSeries

/-- **Example 9.5 over the profinite model of `Ẑ`.**  The pointwise Gauss structure on
`C(Ẑ, Q((t)))`, with `Ẑ` the profinite completion from `RequestProject.QPCF.Profinite`. -/
noncomputable def czHatGaussProfinite : GaussStructure C(ZHat, ℚ⸨X⸩) :=
  continuousMapGauss (X := ZHat) (fieldLaurentGauss ℚ) laurentFloor_continuous

/-- **Example 9.6.**  The Gauss structure on the asymptotic sequence ring `S/∼`,
transported from `C(Ẑ, Q((t)))` (Example 9.5) across the main isomorphism
`governingGenIso`. -/
noncomputable def asymSeqGauss :
    GaussStructure (govGenSubring ⧸ RingHom.ker govGenPhi) :=
  czHatGaussProfinite.transport governingGenIso

/-- **Theorem 9.9 (isomorphism of Gauss structures).**  The governing family map is an
isomorphism in the category `Gauss` between the asymptotic sequence ring `S/∼`
(`asymSeqGauss`) and `C(Ẑ, Q((t)))` (`czHatGaussProfinite`).  Its underlying ring
isomorphism is `governingGenIso`, and it intertwines the floors and the Gauss maps. -/
noncomputable def governingGaussIso :
    GaussIso asymSeqGauss czHatGaussProfinite :=
  GaussIso.ofRingEquiv czHatGaussProfinite governingGenIso

/-- The underlying ring isomorphism of `governingGaussIso` is `governingGenIso`. -/
theorem governingGaussIso_toRingEquiv :
    governingGaussIso.toRingEquiv = governingGenIso := rfl

end QPCF
