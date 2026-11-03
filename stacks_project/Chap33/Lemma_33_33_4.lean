/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic.BaseChange

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.33.4: for a field extension `k'/k`, a proper `k`-scheme `X`, and a coherent sheaf
`ℱ` on `X`, the Euler characteristic of `ℱ` equals that of its pullback to `X_{k'}`. -/

