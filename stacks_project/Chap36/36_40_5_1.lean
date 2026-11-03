/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Comparison.Support

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.RingedSpace

universe u

/- 36.40.5.1: define `K'` as the derived pushforward `R(V → X) _* K`; because `K`
is supported on the closed subset `X \\ U` contained in `V`, this object is canonically
isomorphic to the derived extension by zero `R(V → X) _! K`. -/

