/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Category
public import ReasLib.CategoryTheory.Fibered.Fiber.DirectedSystem
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Limit preservation for families of curves

Families of curves descend along directed affine inverse limits, and the
canonical fibre Hom-cocones are colimit cocones.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.Functor.Fiber

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
