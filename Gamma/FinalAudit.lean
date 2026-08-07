import Gamma.Main

#print axioms QPCF.Gamma.Phi_gamma_surjective
#print axioms QPCF.Gamma.SGamma_eq_SGovGamma
#print axioms QPCF.Gamma.theorem_gamma

-- EP endpoint exercises.
#check QPCF.Gamma.Phi_gamma_surjective QPCF.Gamma.EP
#check QPCF.Gamma.SGamma_eq_SGovGamma QPCF.Gamma.EP
#check QPCF.Gamma.theorem_gamma QPCF.Gamma.EP

-- Powerset endpoint exercises.
#check QPCF.Gamma.Phi_gamma_surjective (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.SGamma_eq_SGovGamma (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.theorem_gamma (⊤ : QPCF.Gamma.GoverningStructure)
