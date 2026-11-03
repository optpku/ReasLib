/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.ClosedSubscheme
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 32.14.1: a closed subscheme over a quasi-compact base change that avoids the fiber
over a point descends, after restricting to an affine neighborhood, to a closed subscheme over
an affine scheme locally of finite presentation over the original base, while continuing to
avoid the corresponding fiber. -/

