/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.FunctionField
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Etale.Small

universe u

/- Lemma 59.67.12: if `k` is algebraically closed and `K / k` has transcendence degree
one, then small étale cohomology of `Spec K` with coefficients in the multiplicative-group
sheaf vanishes in every degree `q ≥ 1`. -/

