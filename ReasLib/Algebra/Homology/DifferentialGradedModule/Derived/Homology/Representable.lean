/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Homology represented by the regular derived module

For a cochain DG algebra `A`, degree-`n` homology on `D(A)` is represented by the regular
derived module with the target shifted by `n`.  Since morphisms in `D(A)` live in a larger
universe than the homology modules, the functorial statement uses `ModuleCat.uliftFunctor`.
The pointwise API removes that implementation detail by returning a cross-universe linear
equivalence.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Derived.Homology

variable {R : Type u} [CommRing R]

variable (A : CochainDGAlgebra.{u, v} R)

end DifferentialGradedModule.Derived.Homology
