/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Canonical
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Stackification with the original scheme Hom universe

Actual local plus codes and an actual small fppf refinement supply the Hom
shrink equivalences. The total objects and the maps to the base are retained.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.StackificationConstruction
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Stackification

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X]
variable (p : X ⥤ Over S) (χ : p.Cleavage)

end AlgebraicGeometry.GroupoidsOver.Stackification
