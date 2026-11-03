/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveForget
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing

/-!
# Additive comparisons on the étale sites of algebraic spaces

Explicit comparisons identify the additive sheaves underlying module direct images
and compare inverse images on the small and spaces étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open Sheaf.InternalModule RingedSite.ToposHom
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
