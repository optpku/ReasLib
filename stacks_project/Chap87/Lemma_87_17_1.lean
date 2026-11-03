/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.QuasiCompact
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u v

/- Lemma 87.17.1: A formal algebraic space has quasi-compact reduction if and
only if it admits a finite affine étale atlas, equivalently a single
representable étale surjection from an affine formal algebraic space. -/

