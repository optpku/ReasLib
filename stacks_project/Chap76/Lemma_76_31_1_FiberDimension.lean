/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension.Target

/-!
# Target-indexed fibre dimensions of morphisms of algebraic spaces

The fibre dimension at a target point is the supremum of the relative
dimensions along the set-theoretic fibre. The following checks retain the
computation and bound specifications.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.31.1: The target-indexed fibre dimension and its specifications. -/

