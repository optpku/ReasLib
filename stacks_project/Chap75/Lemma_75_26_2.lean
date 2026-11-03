/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.FiberFinrank

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits

noncomputable section

universe u

/- Lemma 75.26.2 (1): formation of the fiber cohomology finrank function commutes
with arbitrary cartesian base change. -/

/- Lemma 75.26.2 (2): every fiber cohomology finrank function is upper
semicontinuous. -/

/- Lemma 75.26.2 (3): every level set of a fiber cohomology finrank function is
locally constructible in `Y`. -/

