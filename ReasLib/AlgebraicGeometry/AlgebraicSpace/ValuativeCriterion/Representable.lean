/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion

/-!
# Relative representability and the valuative criterion for algebraic spaces

This module re-exports relative representability, which tests whether pullbacks along
maps from objects in the image of a functor are represented by objects of its source.
It also re-exports the valuative criterion for morphisms of algebraic spaces. The
uniqueness part asks for at most one lift of each valuative square, and the existence
part asks for a lift after a dominating extension of the valuation ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence
end AlgebraicGeometry.AlgebraicSpace
