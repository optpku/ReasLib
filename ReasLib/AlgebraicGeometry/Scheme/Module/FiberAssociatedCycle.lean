/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization

/-!
# Inputs for associated cycles on fibers

This module reexports associated cycles of coherent sheaves in a fixed
dimension, pullback of coherent sheaves between locally Noetherian schemes,
and specialization of cycles over a discrete valuation ring. Together these
provide the operations for restricting a coherent sheaf to a fiber and
studying its associated cycle under specialization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
