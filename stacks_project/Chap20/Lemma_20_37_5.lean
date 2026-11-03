/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Limit

/-
Lemma 20.37.5: if the local Milnor `R¹ lim` term vanishes after arbitrary neighborhood
shrinkings and the cohomology transition maps into a fixed stage are eventually injective, then
the canonical map from the derived limit to that stage is injective on the chosen cohomology
stalk.  The canonical stage projection is owned by `IsDerivedLimit`; no product presentation is
exposed in the chapter statement.
-/

@[stacks 0D61 "cohomology stage map"]
#check @cohomologyStageMap

end
