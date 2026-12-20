/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.OpenImmersion
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Open-immersion covariance of locally quasi-finite lower shriek

Sheafification of finite-support covariance gives covariance of lower shriek.
Its stalk maps are induced by composition of geometric lifts with the open immersion.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y)
variable [IsOpenImmersion j] [LocallyQuasiFinite f]

section SheafCovariance

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end SheafCovariance

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public stalk maps.
set_option backward.privateInPublic true in
/-- Composing a geometric lift with an open immersion gives a geometric lift
along the original morphism. -/
private def fiberOpenImmersion (ybar : GeometricPoint Y)
    (x' : Fiber (j ≫ f) ybar) : Fiber f ybar :=
  Fiber.of (x'.lift ≫ j) (by simpa only [Category.assoc] using x'.fac)

section Stalks

variable (ybar : GeometricPoint Y)

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public stalk maps.
set_option backward.privateInPublic true in
/-- A lift of a geometric point of `X'` over `ȳ` to an étale `X'`-scheme is the
same lift of the image point of `X` to the restricted étale `X`-scheme. -/
private def restrictionFiberElement (x' : Fiber (j ≫ f) ybar) (U : X'.Etale)
    (φ : (toSmallEtalePoint x'.point).fiber.obj U) :
    (toSmallEtalePoint (fiberOpenImmersion j f ybar x').point).fiber.obj
      ((etaleRestriction j).obj U) :=
  (CategoryTheory.Over.homMk φ.left (by
      change φ.left ≫ (U.hom ≫ j) = x'.lift ≫ j
      exact CategoryTheory.Over.Hom.w_assoc φ j) :
    (toSmallEtalePoint (fiberOpenImmersion j f ybar x').point).fiber.obj
      ((etaleRestriction j).obj U))

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the complete private geometric-lift transports.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the complete private geometric-lift transports.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the complete private geometric-lift transports.

variable [LocallyOfFiniteType f]

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end Stalks

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale

end

end
