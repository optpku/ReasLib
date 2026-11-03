/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints

/-!
# Embedded associated points of scheme modules

This leaf builds the embedded-point predicate for a module from its associated
points and specialization.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Set TopologicalSpace

variable {X : Scheme.{u}} (F : X.Modules)

end AlgebraicGeometry.Scheme.Modules
