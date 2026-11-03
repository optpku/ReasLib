/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe.Stratification
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.GerbeStratification

/- Lemma 101.29.3 (1): a stack with quasi-compact inertia admits a well-ordered
stratification by reduced locally closed gerbes dense in their closed remainders. -/

/- Lemma 101.29.3 (2): the strata can instead all be chosen quasi-compact. -/

/- Lemma 101.29.3 (3): the dense strata can be chosen as the largest open gerbes
in the reduced closed substacks on the successive remainders. -/

/- Lemma 101.29.3 (4): maximal dense stratifications are canonical up to order
isomorphism of the indices and equality of the substack object properties. -/

end AlgebraicGeometry.AlgebraicStack.GerbeStratification
