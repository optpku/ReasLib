/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong

/-!
# Completion along a closed subset

This module reexports the completion-along module, which brings together the
topology on points of algebraic spaces, representability, the Yoneda embedding,
and pullbacks. The completion construction is described by the subfunctor of
the functor of points consisting of maps from schemes whose point images lie in
the chosen closed subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
