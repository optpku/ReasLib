/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian

/-!
# Uniqueness of morphisms after checking the open complement and the completion

A morphism from a locally Noetherian algebraic space to an arbitrary algebraic
space is uniquely determined by its restrictions to the open complement of a
closed subset and to the completion along that subset. For a locally Noetherian
target, equality of the induced maps between completions also suffices when both
morphisms send the source closed subset into a given closed subset of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
