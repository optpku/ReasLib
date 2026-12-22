/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients

/-!
# Lower shriek of modules along étale morphisms of algebraic spaces

For an étale morphism `j : U ⟶ X`, the functor `j_!` is extension by zero of `𝒪`-modules:
sheafification of the coproduct-indexed presheaf left adjoint of étale restriction.
Its adjunction and exactness describe étale extension by zero.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

/-- Factorizations of a scheme étale over `X` through an étale morphism `U ⟶ X`, as `S`-points
of `U` lying over the structure morphism. The index type is small, so the coproduct formula
for extension by zero is a coproduct in `ModuleCat.{u}`. -/
def lowerShriekIndex (f : U ⟶ X) [Etale f] (V : smallEtaleSite X) : Type u :=
  { p : U.functorOfPoints.obj (op V.left) // yonedaEquiv.symm p ≫ f = V.hom }

section HomEquivalence

-- Local declaration justification (metaprogramming implementation): The exposed Hom
-- equivalence uses concrete private maps while keeping their names out of the public API.
set_option backward.privateInPublic true

end HomEquivalence

end AlgebraicGeometry.AlgebraicSpace.Modules
