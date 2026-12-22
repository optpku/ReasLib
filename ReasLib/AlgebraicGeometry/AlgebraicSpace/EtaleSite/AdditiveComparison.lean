/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveForget
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing

/-!
# Additive comparisons on the étale sites of algebraic spaces

Explicit comparisons identify the additive sheaves underlying module direct images
and compare inverse images on the small and spaces étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open Sheaf.InternalModule
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}

/-- Additivity of a specified map between underlying type-valued sheaves. -/
def typeHomIsAdditive {X : AlgebraicSpace S}
    {F G : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}}
    (f : (EtaleAdditive.ForgetComparison.forgetAdd X).obj F ⟶ (EtaleAdditive.ForgetComparison.forgetAdd X).obj G) : Prop :=
  ∀ U (x y : F.obj.obj U), ConcreteCategory.hom (f.hom.app U) (x + y) =
    @Add.add (G.obj.obj U) inferInstance
      (ConcreteCategory.hom (f.hom.app U) x) (ConcreteCategory.hom (f.hom.app U) y)

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
