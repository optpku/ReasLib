/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening

/-!
# Directed algebraic-space thickening colimits

A sheaf on `(Sch/S)_fppf` is a nonempty directed colimit of algebraic spaces along
thickening transitions when the stages are algebraic spaces, each transition
is a relative thickening, and the sheaf is isomorphic to a colimit cocone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsDirectedAlgebraicSpaceThickeningColimit

end IsDirectedAlgebraicSpaceThickeningColimit

namespace IsFormalAlgebraicSpace

end IsFormalAlgebraicSpace

end AlgebraicGeometry
