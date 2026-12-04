/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Pullback and tensor-invertible modules on algebraic spaces

This module re-exports the monoidal structure on modules over the small étale site,
the tensor and unit comparisons for pullback, and the theory of tensor-invertible
objects. These are the ingredients for transporting a tensor inverse along pullback.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules
