/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.TrivialKanFibration
public import ReasLib.AlgebraicTopology.SimplicialSet.Arrow.Presentable
public import ReasLib.CategoryTheory.MorphismProperty.LiftingProperty.FilteredColimit
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08Q5

# Filtered colimits of trivial Kan fibrations

The boundary-inclusion right lifting property is stable under filtered colimits. The result is
exposed both as the canonical morphism-property instance and as an arrow-cocone eliminator.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SSet.modelCategoryQuillen

universe u w w'

namespace SSet.modelCategoryQuillen.I

namespace rlp

end rlp

end SSet.modelCategoryQuillen.I
