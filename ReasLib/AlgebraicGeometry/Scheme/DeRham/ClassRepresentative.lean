/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The constant integer sheaf for de Rham class representatives

For a scheme `X`, `ClassRepresentative.integerObject X` places the constant
integer sheaf in cohomological degree zero in the derived category of abelian
sheaves on the Zariski site of `X`. This supplies a degree-zero source object
for discussing integral classes alongside the de Rham complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.ClassRepresentative

-- Local instance justification (defeq pin): the coefficient localization is the same canonical module-sheaf presentation used by CanonicalAction.unitObject and DerivedPushforward.derivedComplex.

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The constant integer sheaf placed in degree zero in the additive derived category. -/
noncomputable abbrev integerObject (X : Scheme.{u}) :=
  (DerivedCategory.singleFunctor
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
      (TopCat.Sheaf.constantIntegerSheaf X)

end AlgebraicGeometry.Scheme.DeRham.ClassRepresentative
