/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import Mathlib.CategoryTheory.Elements

/-!
# Lifts of geometric points on the small étale site

For a geometric point of an algebraic space over a base scheme, `OverLift` describes
the fiber of an object of the small étale site at that point. Its elements are maps
over the base from the spectrum of the geometric point's field to the étale scheme,
whose composite with the map to the algebraic space is the given geometric point.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- A lift of a geometric point `xbar` of `X` through a scheme `U` étale over `X` is a
morphism of schemes over `S` from `Spec(xbar.K)` to `U` making the triangle over `X`
commute. -/
structure OverLift (xbar : GeometricPoint X) (U : smallEtaleSite X) where
  /-- The morphism of schemes over `S` lifting `xbar` through `U`. -/
  hom : Over.mk xbar.structureHom ⟶ U.left
  /-- The lift is compatible with the morphisms into `X`. -/
  fac : ofOverMap hom ≫ U.hom = xbar.hom

namespace OverLift

/-- Construct a lift of a geometric point through an étale scheme over `X`. -/
def of {xbar : GeometricPoint X} {U : smallEtaleSite X}
    (hom : Over.mk xbar.structureHom ⟶ U.left)
    (fac : ofOverMap hom ≫ U.hom = xbar.hom) : OverLift xbar U where
  hom := hom
  fac := fac

end OverLift

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
