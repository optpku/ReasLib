/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong.AffineTypes
import StacksCheckRecall

/-!
# Types of the recompletion of an affine formal algebraic space

Completion along a closed subset of the reduction preserves affineness,
McQuillan and Noetherian properties. Countable indexing and adic* are preserved
when the complement is quasi-compact.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace (Points)
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 87.37.6 (1): Completion of an affine formal algebraic space along a closed subset of its
reduction is affine. -/

/- Lemma 87.37.6 (2): Completion of a McQuillan affine formal algebraic space along a closed
subset of its reduction is McQuillan. -/

/- Lemma 87.37.6 (3): Completion of a countably indexed affine formal algebraic space is countably
indexed when the closed subset has compact complement in its reduction. -/

/- Lemma 87.37.6 (4): Completion of an adic* affine formal algebraic space is adic* when the
closed subset has compact complement in its reduction. -/

/- Lemma 87.37.6 (5): Completion of a Noetherian affine formal algebraic space along a closed
subset of its reduction is Noetherian. -/

