/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Separation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.EtaleDescent
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Colimits

/-!
# Pullbacks of formal algebraic spaces

On a chosen big fppf site, formal algebraic spaces are closed under pullbacks
over a sheaf whose diagonal is representable by algebraic spaces. Affine and
McQuillan formal algebraic spaces are closed under pullbacks over a separated
formal algebraic space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsAffineFormalAlgebraicSpace

end IsAffineFormalAlgebraicSpace

namespace IsMcQuillan

end IsMcQuillan

namespace IsFormalAlgebraicSpace

end IsFormalAlgebraicSpace

end AlgebraicGeometry
