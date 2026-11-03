/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Commutation
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

noncomputable section

universe u

/- Lemma 42.38.9 (1): each Chern component of a finite locally free module is
central in the full Chow cohomology ring. -/

/- Lemma 42.38.9 (2): every finite-support graded bivariant class commutes,
degreewise, with the canonical Chern component after pulling the finite locally
free module back. -/

/- Lemma 42.38.9 (3): cap operations by Chern components of two finite locally
free modules commute on every relative Chow class. -/

