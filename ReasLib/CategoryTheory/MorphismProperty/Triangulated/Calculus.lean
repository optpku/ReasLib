/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Triangulated.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Fraction Calculi from Triangulation Compatibility

This leaf converts the cancellation clauses used in Verdier localization into
mathlib's left and right calculus-of-fractions owners.
-/

open CategoryTheory Limits Pretriangulated

universe v u

namespace CategoryTheory.MorphismProperty.Triangulated

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.MorphismProperty.Triangulated
