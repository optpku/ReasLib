/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# Imports for impurity of scheme modules

This module re-exports the fiber and associated-point tools used in studying
relative associated points. It also re-exports étale neighbourhoods of a point,
including the elementary neighbourhoods that induce residue field isomorphisms.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

namespace Impurity

end Impurity

end AlgebraicGeometry.Scheme.Modules
