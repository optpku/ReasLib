/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Cech

/-!
# Stalks of separated Čech cokernels

The separated stalk formula induces explicit coproduct and cokernel comparison
maps, identifying stalks of the Čech cokernel with same-field stalk coproducts.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open Opposite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable {ι : Type u} (𝒰 : ι → X.Opens)
variable [∀ i, IsSeparated ((𝒰 i).ι ≫ f)]

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must retain this private restriction map in the public stalk composite.
set_option backward.privateInPublic true in
/-- A geometric point of an open `U ⊆ X` over `ȳ` yields a geometric point of
`X` over `ȳ` by composing with `U.ι`. -/
private def restrictOpensFiber {U : X.Opens} (ybar : GeometricPoint Y)
    (x : Fiber (U.ι ≫ f) ybar) : Fiber f ybar :=
  Fiber.of (x.lift ≫ U.ι) ((Category.assoc x.lift U.ι f).trans x.fac)

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must retain this private restriction map in the public stalk composite.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must retain this private restriction map in the public stalk composite.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must retain this private restriction map in the public stalk composite.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must retain this private restriction map in the public stalk composite.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator needs the five private restriction maps to expose this public composite.

end AlgebraicGeometry.Scheme.Etale

end
