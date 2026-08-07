import Forward.Part3Final

/-! # Part III headline audit: the mechanized converse and its axioms.

This file exercises the certified converse of the partial-quotient description
at the profinite base and prints its axiom dependencies.  All must report
`[propext, Classical.choice, Quot.sound]`.

The converse — corrected Definition 3.2 ⟹ governance — is the `Forward/Part3*`
route: germ construction and coherence, the continuous family, and the
membership statement, culminating in the space equality
`SCF_TR'_eq_govGenSubring : SCF_TR' = govGenSubring`.  `Forward.Part3Final`
imports only `Forward.Part3Family`, not `RequestProject.ConverseBridge`; the
latter is a retired earlier route whose sorried statements lie outside every
dependency cone (see the banner at the top of that file). -/

-- The certified converse (membership) and the resulting space equality.
#print axioms QPCF.correctedDef32TR'_mem_govGenSubring
#print axioms QPCF.SCF_TR'_eq_govGenSubring
-- The governance-ring isomorphism transported to the continued-fraction space.
#print axioms QPCF.theorem_4_4_TR
