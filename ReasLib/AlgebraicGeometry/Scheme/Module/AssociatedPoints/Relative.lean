/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints

/-!
# Imports for relative associated points

This module gathers scheme fibers and the associated-point imports for
module sheaves. The relative viewpoint uses the associated points of the
module pulled back to each fiber of a scheme morphism.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
