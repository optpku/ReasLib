/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.OpenPullback
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Localization of cycle groups at an open subscheme

This file defines the fixed-degree cycle-group maps associated to an open subscheme and its
reduced closed complement, packages them as a short complex, and states its exactness.
-/

@[expose] public section

open CategoryTheory Function

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup.Localization

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

end AlgebraicGeometry.CycleGroup.Localization
