/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Hilbert

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 108.5.10 (1): tensoring with an invertible module identifies the Quot functors. -/

/- Lemma 108.5.10 (2): tensoring identifies the open and closed Hilbert loci for
P and fun t ↦ P (t + 1). -/

