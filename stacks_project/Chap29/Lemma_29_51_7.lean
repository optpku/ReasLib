/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.GenericallyFinite.Integral
import StacksCheckRecall

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 29.51.7: for a dominant locally finite type morphism of integral schemes, the induced
function-field extension has transcendence degree zero if and only if it is finite-dimensional,
if and only if the morphism is finite between suitable nonempty affine opens, if and only if the
fiber over the target generic point consists only of the source generic point. -/

/- Lemma 29.51.7 (conditional extension): if the morphism is quasi-compact or separated, the
preceding conditions are also equivalent to finiteness over the preimage of a nonempty affine
open of the target. -/

