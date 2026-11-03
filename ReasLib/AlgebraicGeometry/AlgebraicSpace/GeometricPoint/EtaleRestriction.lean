/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.AtlasLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Pointed scheme refinements for étale restriction

Postcomposition preserves geometric-point lifts. Pulling a scheme chart back to a scheme
atlas supplies pointed étale refinements in the domain of an étale morphism of spaces.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
