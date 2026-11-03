/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.AbsoluteNoetherianApproximation
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Proposition 32.5.4: every quasi-compact and quasi-separated scheme is an inverse limit of
schemes of finite type over `ℤ` with affine transition morphisms. -/

