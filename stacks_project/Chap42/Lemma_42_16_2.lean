/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints.FunctionField
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 42.16.2: a proper dominant morphism of integral schemes that induces a finite
extension of function fields is finite over an open neighborhood of any target point whose
local ring has dimension one, provided the target is locally Noetherian. -/

