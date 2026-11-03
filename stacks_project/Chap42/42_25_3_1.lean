/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroCycle.Components

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

/- 42.25.3.1: The `k`-cycle cut out by a section of an invertible module equals the locally
finite, generic-multiplicity-weighted sum of the `k`-cycles cut out on the `(k + 1)`-dimensional
irreducible components. -/

