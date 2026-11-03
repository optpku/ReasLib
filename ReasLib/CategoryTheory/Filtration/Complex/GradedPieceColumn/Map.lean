/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors.Map
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for maps of graded-piece columns

This leaf exposes evaluation and additive computation for the map on a fixed reindexed
graded-piece column.  The column construction and homology comparison remain in the base file.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.GradedPiece.Column

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]
variable {K L : FilteredComplex C}

end CategoryTheory.FilteredComplex.GradedPiece.Column
