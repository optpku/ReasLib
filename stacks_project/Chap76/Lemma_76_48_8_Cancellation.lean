/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import stacks_project.Chap67.Lemma_67_37_4_Smooth
public import stacks_project.Chap76.Definition_76_48_1_LocalCompleteIntersection

/-!
# Cancellation of local complete intersection against smooth postcomposition

If a composite morphism of algebraic spaces is a local complete intersection
and the second factor is smooth, then the first factor is a local complete
intersection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

end AlgebraicGeometry.AlgebraicSpace
