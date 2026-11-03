/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SplitEpiFactorization
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.9.8

The split-epimorphic mapping-cocone factorization is owned by
`ReasLib.Algebra.Homology.CochainComplex.MappingCone.SplitEpiFactorization`.  The chapter entry
keeps the Stacks label while exposing the atomic factorization, retract, computation, and
boundedness APIs.
-/

namespace CochainComplex

@[stacks 0642]
#check @SplitEpiFactorization.obj
@[stacks 0642]
#check @SplitEpiFactorization.desc
@[stacks 0642]
#check @SplitEpiFactorization.projection
@[stacks 0642]
#check @SplitEpiFactorization.section_
@[stacks 0642]
#check @SplitEpiFactorization.coconeMap
@[stacks 0642]
#check @SplitEpiFactorization.map

end CochainComplex
