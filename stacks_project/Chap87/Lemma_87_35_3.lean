/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.StructureSheaf.Cohomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 87.35.3: the structure sheaf of a countably indexed affine formal
algebraic space has vanishing étale cohomology in every positive degree. -/

