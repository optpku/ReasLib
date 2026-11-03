/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.IdealPower
import StacksCheckRecall

open AlgebraicGeometry

universe u

/-
Lemma 30.10.2: Let `X` be a Noetherian scheme, let `ℱ` be a coherent module on `X`, and let
`I` be the quasicoherent ideal sheaf defining a closed subscheme. Then `I ^ n ℱ = 0` for some
`n : ℕ` if and only if the support of `ℱ` is contained set-theoretically in the closed subscheme.
-/

