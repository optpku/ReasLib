/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.IntegralClosure
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

universe u

/- Lemma 67.48.1. Every quasi-coherent algebra on an algebraic space contains a
quasi-coherent subalgebra whose sections on each affine étale chart are exactly the
integral closure of the structure ring inside the original section algebra. -/

