/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.RelativeNoetherianApproximation
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 32.7.1: every morphism between quasi-compact, quasi-separated schemes is the limit of
a common directed inverse system of morphisms between schemes of finite type over `ℤ`, with
affine transition morphisms on both sources and targets. -/

