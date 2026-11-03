/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Map

/-!
# Morphisms of completions along closed subsets

A morphism of algebraic spaces sending a closed subset `T` into a closed subset
`T'` induces a morphism of completions `completionAlong X T ⟶ completionAlong Y T'`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
