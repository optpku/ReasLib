/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Homology

/-!
# Edge maps for filtered homological complexes

This module provides the canonical projection from a filtration stage to its associated graded
piece and predicates characterizing the two directions of a homological edge map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

namespace Stage

end Stage

namespace Homology

variable [CategoryWithHomology C]

namespace IsEdgeToGradedPiece

end IsEdgeToGradedPiece

namespace IsEdgeFromGradedPiece

end IsEdgeFromGradedPiece

end Homology
end HomologicalComplex.Filtered
end CategoryTheory
