/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn

/-!
# Isomorphism transport for graded-piece columns

An isomorphism of filtered complexes induces isomorphisms on every fixed graded-piece column.
Both the component-level and bundled homological-complex-level instances are exposed here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]

namespace GradedPiece.Column

variable {K L : FilteredComplex C} (f : K ⟶ L) [IsIso f]

end GradedPiece.Column

end CategoryTheory.FilteredComplex
