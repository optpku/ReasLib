/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity

/-!
# Imports for impurity over a base scheme

This module re-exports the impurity imports for work over a base scheme.
They provide associated-point and fiber tools, and pointed étale
neighbourhoods for studying the base locally.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Impurity

universe u

variable {X S T : Scheme.{u}}

namespace Over

end Over

end AlgebraicGeometry.Scheme.Modules.Impurity
