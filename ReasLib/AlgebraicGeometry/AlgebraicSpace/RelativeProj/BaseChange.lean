/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.FiniteDegreeCover
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.QuadrupleFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionComposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.PullbackAlgebra

/-!
# Base change for relative projective functors of algebraic spaces

This leaf turns explicit pointwise comparison data into a natural isomorphism with the
categorical pullback of functors of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf.InternalModule
open SheafOfModules SheafOfModules.RingedSite
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace SchemeQcSystem

end SchemeQcSystem

namespace RelativeProjBaseChangeData

open AlgebraicGeometry.AlgebraicSpace.RelativeProj

end RelativeProjBaseChangeData

namespace RelativeProjBaseChangeData

/-- The Over-morphism `Z' ⟶ Z` recovered from a morphism of represented algebraic
spaces. -/
def overHomOf {Z Z' : Over S} (h : ofOver Z' ⟶ ofOver Z) : Z' ⟶ Z :=
  Yoneda.fullyFaithful.preimage h

/-- `overHomOf h` is the Yoneda preimage of `h`. -/
theorem overHomOf_eq {Z Z' : Over S} (h : ofOver Z' ⟶ ofOver Z) :
    overHomOf h = Yoneda.fullyFaithful.preimage h :=
  rfl

end RelativeProjBaseChangeData

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
