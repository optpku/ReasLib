/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import stacks_project.Chap65.Lemma_65_16_1_ChangeOfBase
public import stacks_project.Chap70.Lemma_70_18_1_FinitePresentationOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.BaseChange

/-!
# Compatibility checks for finite-presentation base change

The ambient and restricted base-change APIs are supplied by shared owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.isoOfFunctorOfPoints :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S},
    (X.functorOfPoints ≅ Y.functorOfPoints) → (X ≅ Y))

end AlgebraicGeometry.AlgebraicSpace
