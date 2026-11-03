/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening

/-!
# Directed colimits of formal algebraic spaces

Nonempty directed colimits along relative thickenings preserve formal algebraic
spaces, and affine formal algebraic spaces in particular, when the colimit
satisfies the fixed-site presentation condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry
namespace IsAffineFormalAlgebraicSpace

end IsAffineFormalAlgebraicSpace

namespace IsFormalAlgebraicSpace

end IsFormalAlgebraicSpace
end AlgebraicGeometry
