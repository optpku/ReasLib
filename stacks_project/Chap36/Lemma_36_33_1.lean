/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Coherent

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 36.33.1: if `R` is coherent, `X` is of finite presentation over `R`, and `G` is
finitely presented and flat over `R` with proper support over `R`, then every
`H^i(X, G)` is a coherent `R`-module. -/

