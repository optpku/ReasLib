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

public import ReasLib.CategoryTheory.Filtration.GradedPieces
public import ReasLib.CategoryTheory.Filtration.Object

/-! # Graded pieces of decreasing families of subobjects -/

@[expose] public section

namespace CategoryTheory.DecreasingFiltration

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C] {A : C}

/-- The graded piece of a decreasing family of subobjects. -/
@[stacks 0121 "graded pieces of decreasing filtrations"]
noncomputable abbrev gradedPiece (F : DecreasingFiltration A) (p : ℤ) : C :=
  (FilteredObject.gr p).obj F.toFilteredObject

lemma gradedPiece_eq_cokernel (F : DecreasingFiltration A) (p : ℤ) :
    F.gradedPiece p = cokernel (F.succInclusion p) := rfl

end CategoryTheory.DecreasingFiltration
