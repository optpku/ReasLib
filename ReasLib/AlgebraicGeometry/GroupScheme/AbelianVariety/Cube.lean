/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.DescentLocus
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import
  ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.CategoryTheory.Monoidal.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety

/-!
# Pullback comparison for the theorem of the cube

In the setting of the theorem of the cube for line bundles on abelian varieties, this module
gives a private comparison of iterated pullbacks of a module sheaf. If two morphisms agree
after precomposition, the iterated pullbacks are canonically isomorphic via pullback along
the common composite.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.AbelianVariety

/-- Equal composites induce canonically isomorphic iterated pullbacks of a module sheaf. -/
private noncomputable def pullbackPullbackIsoOfCompEq
    {X Y Z : Scheme.{u}} (s : X ⟶ Y) (f g : Y ⟶ Z) (M : Z.Modules)
    (h : s ≫ f = s ≫ g) :
    ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback f).obj M)) ≅
      ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback g).obj M)) :=
  -- Compare both iterated pullbacks through the common pullback along the equal composite.
  (Scheme.Modules.pullbackComp s f).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    ((Scheme.Modules.pullbackComp s g).app M).symm

end AlgebraicGeometry.AbelianVariety
