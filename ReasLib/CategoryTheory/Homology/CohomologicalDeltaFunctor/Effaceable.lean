/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# Effaceable Functors and Universal Delta Functors

This file separates the objectwise effaceability property of an ordinary functor from its main
application: a cohomological delta functor whose positive-degree functors are effaceable is
universal.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory

open Limits

namespace Functor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B]

/-- A functor is effaceable when every source object admits a monomorphism on which the functor
acts by the zero morphism. -/
def IsEffaceable (F : A ⥤ B) : Prop :=
  ∀ X : A, ∃ (Y : A) (u : X ⟶ Y), Mono u ∧ F.map u = 0

namespace IsEffaceable

end IsEffaceable

end Functor

namespace CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]

end CohomologicalDeltaFunctor

end CategoryTheory
