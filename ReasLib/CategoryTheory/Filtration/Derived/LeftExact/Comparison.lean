/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Functors

/-! # Mapping the graded pieces of finite filtered objects -/

@[expose] public section

namespace CategoryTheory.FilteredObject.Finite

open Limits

variable {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasCokernels A]

/-- Apply a functor after evaluating the `p`-th graded piece of a finite filtered object. -/
noncomputable abbrev termwiseFunctor (F : A ⥤ B) (p : ℤ) : Finite A ℤᵒᵖ ⥤ B :=
  inclusion A ℤᵒᵖ ⋙ gr p ⋙ F

end CategoryTheory.FilteredObject.Finite
