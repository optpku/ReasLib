/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalizedSequence

/-!
# Imports for base change of normalized blowup sequences

This module re-exports the normalized blowup sequence imports and the
categorical predicate for pullback squares. Pullback squares express the
base change of scheme morphisms.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.NormalizedBlowupSequence

end AlgebraicGeometry.Scheme.NormalizedBlowupSequence
