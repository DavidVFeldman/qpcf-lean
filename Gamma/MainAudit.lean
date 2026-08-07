import Gamma.Definitions

#print axioms QPCF.Gamma.gammaRemainder_nonempty
#print axioms QPCF.Gamma.exists_free_ultrafilter_containing
#print axioms QPCF.Gamma.SGamma_mono
#print axioms QPCF.Gamma.regression_one_mem_SGamma
#print axioms QPCF.Gamma.regression_sqrtTwo_not_mem_SGamma

-- The two requested regression headlines specialized to the bottom structure.
#check QPCF.Gamma.regression_one_mem_SGamma QPCF.Gamma.EP
#check QPCF.Gamma.regression_sqrtTwo_not_mem_SGamma QPCF.Gamma.EP

-- Sanity exercise of the top powerset structure as well.
#check QPCF.Gamma.regression_one_mem_SGamma (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.regression_sqrtTwo_not_mem_SGamma (⊤ : QPCF.Gamma.GoverningStructure)
