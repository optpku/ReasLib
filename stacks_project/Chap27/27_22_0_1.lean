/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Grassmannian.Functor
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- 27.22.0.1: for natural numbers `k` and `n` satisfying `0 < k` and `k < n`, `G(k, n)` is
the contravariant functor from schemes to sets classifying rank-`n - k` locally free quotients
of the free rank-`n` module sheaf. -/

