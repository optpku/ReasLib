/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.LocallyQuasiFinite
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.FormalAlgebraicSpace Limits

universe u

/- Lemma 87.9.11: a map of presheaves from an affine formal algebraic space,
including its presentation size condition, that is representable by algebraic
spaces and locally quasi-finite is representable by schemes. -/

