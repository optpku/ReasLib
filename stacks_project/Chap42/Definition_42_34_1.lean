/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowCohomology

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 42.34.1: For `X` locally of finite type over the universally catenary
dimensioned base `(S, δ)`, the Chow cohomology ring `A⁎(X)` is graded by
`Aⁿ(X ⟶ X)`.  No commutativity assertion is made. -/

