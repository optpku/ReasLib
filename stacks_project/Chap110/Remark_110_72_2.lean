/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctionField
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor.FunctionField
import StacksCheckRecall

/-!
# Fppf torsor sections and H¹ over regular bases, without a dimension hypothesis
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/- Remark 110.72.2: restriction of torsor sections and first fppf cohomology
to the function field, for regular bases and for bases whose smooth schemes
have factorial local rings. -/

