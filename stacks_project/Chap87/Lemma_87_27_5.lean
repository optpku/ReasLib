/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan.ClosedImmersion
import StacksCheckRecall

/-!
# Closed immersions into McQuillan affine formal algebraic spaces

A closed immersion into a McQuillan affine formal algebraic space has McQuillan
affine source and corresponds to a continuous homomorphism of weakly admissible
topological algebras that is taut, has closed kernel, and has dense image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace AlgebraicGeometry.AffineFormalAlgebraicSpace

universe u

/- Lemma 87.27.5 -/

