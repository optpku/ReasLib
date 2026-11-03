/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat models for derived tensor products of modules

This leaf records when the canonical two-variable derived-tensor counit is computed by the
ordinary tensor complex.  It is separated from the base tensor instance so users that need only
the derived bifunctor do not acquire the K-flat API.
@stack 064M
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor

variable {R : Type u} [CommRing R]

end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor
