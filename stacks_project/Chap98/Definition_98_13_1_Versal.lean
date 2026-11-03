/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import stacks_project.Chap90.Definition_90_8_1_Smooth
public import stacks_project.Chap94.Definition_94_12_1_Representable
public import stacks_project.Chap98.«98_3_1_1_Functor»

/-!
# Versality at a finite type point

Compatibility checks for the canonical pointwise versality API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

#check (AlgebraicGeometry.GroupoidsOver.residueFieldType :
  ∀ {U : Scheme.{u}} (u0 : U),
    Type u)

#check (AlgebraicGeometry.GroupoidsOver.fromResidueField :
  ∀ {U : Scheme.{u}} (u0 : U),
    Spec (CommRingCat.of (residueFieldType u0)) ⟶ U)

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
