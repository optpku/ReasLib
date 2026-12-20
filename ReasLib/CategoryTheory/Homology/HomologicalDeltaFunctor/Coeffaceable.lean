/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor
public import ReasLib.CategoryTheory.ObjectProperty.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coeffaceable Functors and Universal Homological Delta Functors

This leaf is the lower-indexed companion of the cohomological effaceability API.  It isolates the
epi-cover criterion used to prove universality from any particular derived or sheaf model.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory

open Limits

namespace Functor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B]

/-- A functor is coeffaceable when every target object admits an epimorphism on which the functor
acts by the zero morphism. -/
def IsCoeffaceable (F : A ⥤ B) : Prop :=
  ∀ X : A, ∃ (Y : A) (p : Y ⟶ X), Epi p ∧ F.map p = 0

namespace IsCoeffaceable

end IsCoeffaceable

end Functor

namespace HomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]

end HomologicalDeltaFunctor

end CategoryTheory
