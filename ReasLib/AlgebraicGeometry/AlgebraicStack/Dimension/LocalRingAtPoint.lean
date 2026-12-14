/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothChart
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.LocalRing

/-!
# Dimension of the local ring of an algebraic stack

For a finite type point of a locally Noetherian algebraic stack, the
local-ring dimension is the common value of
`SmoothSchemeChart.localRingDimDiff` along smooth scheme neighbourhoods.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
