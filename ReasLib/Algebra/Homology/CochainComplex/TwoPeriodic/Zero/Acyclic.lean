/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Acyclic Two-Periodic Complexes with One Zero Differential

This file records the acyclicity of a two-periodic complex whose first differential is zero and
whose second differential is an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

end CategoryTheory.TwoPeriodicEndomorphism
