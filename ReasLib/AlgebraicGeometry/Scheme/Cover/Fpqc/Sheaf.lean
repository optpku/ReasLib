/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf

/-!
# Sheaf tests for standard fpqc covers

This module packages the local finite-affine and singleton tests for the
canonical fpqc sheaf condition.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A scheme presheaf satisfies the standard fpqc sheaf condition when it
satisfies the fixed-family condition for every finite standard fpqc cover of
an affine scheme. -/
abbrev satisfiesStandardFpqcSheafProperty (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {T : Scheme.{u}} (cover : StandardFpqcCover T),
    satisfiesSheafPropertyForFamily F cover.U cover.map

/-- A scheme presheaf satisfies the affine faithfully-flat singleton sheaf
condition when it satisfies descent for every flat surjective map between
affine schemes. -/
abbrev satisfiesAffineFaithfullyFlatSingletonSheafProperty
    (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {U V : Scheme.{u}} (f : V ⟶ U) [IsAffine U] [IsAffine V] [Flat f] [Surjective f],
    satisfiesSheafPropertyForFamily F (fun _ : Unit ↦ V) (fun _ ↦ f)

end AlgebraicGeometry
