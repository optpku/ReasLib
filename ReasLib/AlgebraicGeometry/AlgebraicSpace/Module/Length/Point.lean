/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Noetherian

/-!
# Length of a module at an ordinary point

Numerical length at a point is the supremum of the geometric-stalk lengths above it.
For coherent modules it agrees with geometric-stalk length and the chartwise length predicate.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
