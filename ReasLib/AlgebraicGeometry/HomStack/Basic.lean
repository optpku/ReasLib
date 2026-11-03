/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.InGroupoids
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Chosen

/-!
# Mapping stacks with scheme domain

The mapping category over a test scheme is the target groupoid over the product
of that test scheme with the domain.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
