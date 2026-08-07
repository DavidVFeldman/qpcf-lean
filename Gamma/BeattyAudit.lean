import Gamma.Beatty

/-! # γ₅ audit: headline prints for the Beatty slice. -/

namespace QPCF.Gamma

-- The Beatty instance corollary (`theorem_gamma` at `BeattyStructure`).
#check @beatty_isomorphism
#print axioms beatty_isomorphism

-- Both containments of the chain.
#check @EP_le_BeattyStructure
#check @BeattyStructure_le_top

-- Lower separator (fully proved, no `sorry`).
#print axioms lower_separator

-- Upper separator and strict chain (now sorry-free: the density dichotomy is proved).
#print axioms upper_separator
#print axioms strict_chain

-- The density dichotomy (formerly the single permitted `sorry`, now fully proved
-- via `visits_syndetic`/`cong_compl_cells`).
#print axioms beatty_nonsquares_infinite
#print axioms visits_syndetic
#print axioms cong_compl_cells

end QPCF.Gamma
