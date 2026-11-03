/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.Jacobson
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

universe u

/- Lemma 82.2.4. Over a Jacobson base whose dimension function vanishes on closed points,
the relative dimension at the generic point of an integral closed subspace agrees with its
topological dimension and its closed-point codimensions and local-ring dimensions. -/

