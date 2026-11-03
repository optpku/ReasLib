/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure.Tame
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.113.5

@stack 09EE

The reusable owners live in `ReasLib.FieldTheory.Galois.IntegralClosure.Tame` and
`ReasLib.RingTheory.Ideal.Cotangent.Inertia.ResidueField`.  This chapter file is a source-facing
recall block.  In particular, no quotient equivalence is chosen from a surjectivity proof: the
explicit forward map and its bijectivity are the canonical data/proposition split used downstream.
-/

/- The source notation `P` and `I_t` is represented directly by `Ideal.wildInertia` and
`Ideal.tameInertia`; no chapter aliases are exported. -/

namespace Lemma_15_113_5

/- The wild/tame inertia exact sequence is the canonical group extension
`1 ⟶ P ⟶ I ⟶ I_t ⟶ 1`. -/
@[stacks 09EE "wild-tame inertia exact sequence bridge"]
#check (@Ideal.tameExtension)

/- Lemma 15.113.5 (1): `P` is the subgroup of the decomposition group acting trivially on
every associated-graded piece `m ^ n / m ^ (n + 1)`. -/
@[stacks 09EE "Lemma 15.113.5 (1), associated-graded characterization"]
#check (@Ideal.mem_wildInertia_iff_trivial_on_associatedGraded)

/- Lemma 15.113.5 (2): wild inertia is normal in the decomposition group. -/
@[stacks 09EE "Lemma 15.113.5 (2), decomposition-group normality"]
#check (@Ideal.wildInertia_normal_in_stabilizer)

/- Lemma 15.113.5 (3): in positive residue characteristic, wild inertia is a `p`-group. -/

/- The branch and base residue characteristics agree. -/

/- The characteristic-zero half of Lemma 15.113.5 (3). -/

/- The cyclicity clause in Lemma 15.113.5 (4). -/

/- Lemma 15.113.5 (4): tame inertia has order equal to the prime-to-`p` part of `e`. -/

/- Lemma 15.113.5 (5): the explicit quotient map from tame inertia to `μ_e(κ(m))`. -/

/- The inertia-level character induced by the quotient map. -/

/- Lemma 15.113.5: the quotient map agrees with the tame character on inertia classes. -/

/- The tame inertia character has wild inertia as its kernel. -/

/- The tame inertia character is surjective. -/

/- The map in Lemma 15.113.5 (5) is bijective, without choosing a noncanonical inverse. -/

/- Lemma 15.113.5 (6): if the residue extension is separable, wild inertia is exactly the
subgroup acting trivially modulo `m ^ 2`. -/

/- The cotangent representation is the degree-one form of clause (1). -/

/- The quotient map has the residue determinant as its underlying unit on every inertia class. -/

end Lemma_15_113_5
