/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Yoneda
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/- Proposition 32.6.1: A scheme morphism is locally of finite presentation if and only if
its functor of points preserves every directed inverse limit with affine stages. -/

