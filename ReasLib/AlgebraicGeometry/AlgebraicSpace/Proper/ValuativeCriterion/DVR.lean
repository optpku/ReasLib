/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.ValuativeCriterion.DVR

/-!
# Refined Noetherian DVR valuative criterion for properness

A finite-type separated morphism of algebraic spaces into a locally Noetherian
target is proper if factored DVR valuative squares along a dense finite-type
morphism admit dotted lifts.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCriterion.DVR.Along

end ValuativeCriterion.DVR.Along

end AlgebraicGeometry.AlgebraicSpace
