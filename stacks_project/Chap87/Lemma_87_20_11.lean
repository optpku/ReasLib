/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.InfinitesimalStages

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 87.20.11: A locally Noetherian formal algebraic space is the
fppf-sheaf colimit of the canonical finite-order thickenings of its reduction.
Lean stage `n` is source `X_{n+1}`, cut out by the power `n + 1`. -/

