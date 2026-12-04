/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Reduction

/-!
# Reduction of formal algebraic spaces on the chosen fppf site

This module re-exports the theory of reduction on the chosen fppf site.
The reduction is described as the sheaf coequalizer of the kernel pair of the
coproduct of the reductions of the members of an étale affine atlas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

end AlgebraicGeometry.IsFormalAlgebraicSpace
