import Gamma.RNExpansion
import Gamma.Indicator
import Gamma.FixedClass
import Gamma.RNBernoulli
import Gamma.RNPartialQuotients
import Gamma.WorkedExamples
import Gamma.AuxLemmas
import Gamma.ArmAFixedLevel
import Gamma.HuDimension

#print axioms QPCF.Gamma.Phi_gamma_surjective
#print axioms QPCF.Gamma.SGamma_eq_SGovGamma
#print axioms QPCF.Gamma.theorem_gamma
#print axioms QPCF.Gamma.Phi_gamma_eq_zero_iff
#print axioms QPCF.Gamma.SGammaPhi_ker_eq
#print axioms QPCF.Gamma.gamma_gauss_step
#print axioms QPCF.Gamma.gamma_partialQuotients
#print axioms QPCF.Gamma.gamma_partialQuotients_of_irrational
#print axioms QPCF.Gamma.isIdempotentElem_iff
#print axioms QPCF.Gamma.basicInd_eq_iff
#print axioms QPCF.Gamma.isUnit_iff
#print axioms QPCF.Gamma.exists_zero_divisors
#print axioms QPCF.Gamma.isMaximal_iff_eq_evalIdeal
#print axioms QPCF.Gamma.evalIdeal_injective
#print axioms QPCF.Gamma.nonempty_ringEquiv_iff
#print axioms QPCF.Gamma.nonempty_quotientRingEquiv_iff
#print axioms QPCF.Gamma.nonempty_finIso_iff
#print axioms QPCF.Gamma.classification
#print axioms QPCF.Gamma.quotientRingEquiv_EP_Beatty
#print axioms QPCF.Gamma.not_quotientRingEquiv_EP_top
#print axioms QPCF.Gamma.not_quotientRingEquiv_Beatty_top

-- EP endpoint exercises.
#check QPCF.Gamma.Phi_gamma_surjective QPCF.Gamma.EP
#check QPCF.Gamma.SGamma_eq_SGovGamma QPCF.Gamma.EP
#check QPCF.Gamma.theorem_gamma QPCF.Gamma.EP
#check QPCF.Gamma.SGammaPhi_EP_ker_eq

-- Powerset endpoint exercises.
#check QPCF.Gamma.Phi_gamma_surjective (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.SGamma_eq_SGovGamma (⊤ : QPCF.Gamma.GoverningStructure)
#check QPCF.Gamma.theorem_gamma (⊤ : QPCF.Gamma.GoverningStructure)
#print axioms QPCF.rnTail_governed
#print axioms QPCF.rnCoeff_values
#print axioms QPCF.Gamma.indSeq_mem_SGamma
#print axioms QPCF.Gamma.SGammaPhi_indSeq
#print axioms QPCF.Gamma.idempotent_eq_indClass
#print axioms QPCF.Gamma.indClass_eq_iff
#print axioms QPCF.fixedClass_refutation
#print axioms QPCF.rnCoeff_bernoulli
#print axioms QPCF.rnCoeff_odd_zero
#print axioms QPCF.rnTail_governed_bernoulli
#print axioms QPCF.rnTail_partialQuotients
#print axioms QPCF.pq_of_between
#print axioms QPCF.sqrtOneAdd_partialQuotients
#print axioms QPCF.sqrtNinth_class0
#print axioms QPCF.sqrtNinth_class1
#print axioms QPCF.sqrtNinth_class2
#print axioms QPCF.sqrtNinth_class4mod27
#print axioms QPCF.sqrtNinth_class5mod27
#print axioms QPCF.expInv_partialQuotients
#print axioms QPCF.Gamma.basicClopen_subset_iff
#print axioms QPCF.Gamma.basicClopen_eq_empty_iff
#print axioms QPCF.Gamma.basicClopen_eq_univ_iff
#print axioms QPCF.Gamma.laurentPoly_bound
#print axioms QPCF.Gamma.eval_sub_eval_isInt
#print axioms QPCF.Gamma.govAtGamma_polyBound
#print axioms QPCF.Gamma.eventuallyPeriodic_const_on_class
#print axioms QPCF.Gamma.eventuallyPeriodic_residueClass
#print axioms QPCF.Gamma.eventuallyPeriodic_of_finite
#print axioms QPCF.Gamma.eventuallyPeriodic_of_cofinite
#print axioms QPCF.exists_real_with_pq
#print axioms QPCF.fixedLevelSeq_mem
#print axioms QPCF.armA_fixedLevel_refutation
#print axioms QPCF.Gamma.finite_clusters_of_govGamma
#print axioms QPCF.Gamma.closure_range_subset
#print axioms QPCF.Gamma.covering_bound
#print axioms QPCF.Gamma.hu_finite_clusters
#print axioms QPCF.Gamma.hu_closure_countable
#print axioms QPCF.Gamma.hu_dimH_closure
#print axioms QPCF.Gamma.hu_covering
