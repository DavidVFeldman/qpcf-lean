import Gamma.Kernel

#print axioms QPCF.Gamma.gamma_per_cutoff_kernel
#print axioms QPCF.Gamma.SGamma_subset_SGovGamma

-- EP endpoint exercises.
#check QPCF.Gamma.gamma_per_cutoff_kernel QPCF.Gamma.EP
#check QPCF.Gamma.SGamma_subset_SGovGamma QPCF.Gamma.EP

-- Powerset endpoint exercises.
#check QPCF.Gamma.gamma_per_cutoff_kernel (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.SGamma_subset_SGovGamma (⊤ : QPCF.Gamma.GoverningStructure)
