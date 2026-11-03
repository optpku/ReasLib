/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure

/-!
# Reduction of completion of formal algebraic spaces

The reduced induced closed subspace on a closed subset of a reduction is the
reduction of the completion along that subset, with its canonical inclusion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace (Points )

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace Recompletion

variable {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u}

end Recompletion

end AlgebraicGeometry.FormalAlgebraicSpace
