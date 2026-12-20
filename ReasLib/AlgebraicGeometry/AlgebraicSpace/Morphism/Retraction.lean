/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Retractions of morphisms of algebraic spaces over a base

This file records global and étale-local retractions of morphisms of algebraic
spaces that are compatible with a fixed morphism to a base algebraic space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {B X Z : AlgebraicSpace S}

/-- A morphism `i : Z ⟶ X` has a retraction over `B` relative to `f : X ⟶ B` if
some `r : X ⟶ Z` retracts `i` and is compatible with the morphisms to `B`. -/
def HasRetractionOver (i : Z ⟶ X) (f : X ⟶ B) : Prop :=
  ∃ r : X ⟶ Z, i ≫ r = 𝟙 Z ∧ r ≫ i ≫ f = f

/-- A retraction over a base is equivalently a morphism satisfying the
retraction and base-compatibility equations. -/
theorem hasRetractionOver_iff (i : Z ⟶ X) (f : X ⟶ B) :
    HasRetractionOver i f ↔
      ∃ r : X ⟶ Z, i ≫ r = 𝟙 Z ∧ r ≫ i ≫ f = f :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace.Hom
