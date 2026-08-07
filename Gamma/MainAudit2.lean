import Gamma.Germs

#print axioms QPCF.Gamma.gamma_forward
#print axioms QPCF.Gamma.gamma_admissible_germ_governs
#print axioms QPCF.Gamma.threadClass_gammaThreadOf_mem

-- EP endpoint regressions.
#check QPCF.Gamma.gamma_forward QPCF.Gamma.EP
#check QPCF.Gamma.gamma_admissible_germ_governs QPCF.Gamma.EP
#check QPCF.Gamma.threadClass_gammaThreadOf_mem QPCF.Gamma.EP

-- Powerset endpoint regressions.
#check QPCF.Gamma.gamma_forward (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.gamma_admissible_germ_governs (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.threadClass_gammaThreadOf_mem (⊤ : QPCF.Gamma.GoverningStructure)

#print axioms QPCF.Gamma.gamma_canonical_tracking
#print axioms QPCF.Gamma.gamma_germ_limit
#print axioms QPCF.Gamma.gamma_armA_germ_governs
#print axioms QPCF.Gamma.gamma2_engine_armA_germ
