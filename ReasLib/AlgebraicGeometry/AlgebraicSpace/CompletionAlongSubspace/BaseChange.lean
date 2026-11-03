/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Base change of completion along a closed subspace

A morphism of algebraic spaces induces a cartesian square of completions along
a closed subspace and its inverse image. The induced map of completions is
representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlongSubspace

end completionAlongSubspace

end AlgebraicGeometry.AlgebraicSpace
