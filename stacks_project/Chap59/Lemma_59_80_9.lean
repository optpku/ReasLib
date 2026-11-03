/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.FiniteCover

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u

/- Lemma 59.80.9 (1): an affine scheme admits an integral surjective cover on
which every closed subscheme has vanishing positive-degree small-étale
cohomology with finite constant coefficients. -/

/- Lemma 59.80.9 (2): every positive-degree small-étale cohomology class of a
finite constant sheaf on a closed subscheme of an affine scheme is killed after
a finite surjective finite-presentation base change. -/

