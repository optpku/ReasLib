/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace.BaseChange
import StacksCheckRecall

/-!
# Cartesianness of completion along a closed subspace

A morphism of algebraic spaces induces a cartesian square of completions along
a closed subspace and its inverse image, in the fppf functor-of-points
category. In particular the induced map of completions is representable by
algebraic spaces.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits Opposite

noncomputable section

universe u

/- Lemma 87.38.2. Completion along a closed subspace and its inverse image
forms a cartesian square with the ambient morphism. The induced map of
completions is representable by algebraic spaces. -/

