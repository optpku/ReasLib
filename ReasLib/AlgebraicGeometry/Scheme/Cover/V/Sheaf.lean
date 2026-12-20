/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf

/-!
# Standard sheaf tests for valuative covers

This module gives finite affine and singleton standard-cover tests for the
global `V`-sheaf condition.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry

/-- A scheme presheaf satisfies the `V`-sheaf condition when it satisfies the
fixed-family sheaf condition for every `V` covering. -/
abbrev satisfiesVSheafProperty (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {ι : Type w} {T : Scheme.{u}} (family : ι → Scheme.{u})
    (map : ∀ i, family i ⟶ T),
      IsVCovering T family map → satisfiesSheafPropertyForFamily F family map

/-- A scheme presheaf satisfies the standard `V` sheaf condition when it
satisfies the finite affine-family condition for every standard `V` cover. -/
abbrev satisfiesStandardVSheafProperty (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {T : Scheme.{u}} [IsAffine T] (family : AffineFamilyOver T),
    AffineFamilyOver.IsStandardVCover family →
      satisfiesSheafPropertyForFamily F family.U family.map

/-- A scheme presheaf satisfies the singleton standard `V` sheaf condition
when it does so for each affine one-chart family. -/
abbrev satisfiesStandardVSingletonSheafProperty
    (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {U V : Scheme.{u}} [IsAffine U] [IsAffine V] (f : V ⟶ U),
    AffineFamilyOver.IsStandardVCover (AffineFamilyOver.singleton f inferInstance) →
      satisfiesSheafPropertyForFamily F
        (AffineFamilyOver.singleton f inferInstance).U
        (AffineFamilyOver.singleton f inferInstance).map

end AlgebraicGeometry
