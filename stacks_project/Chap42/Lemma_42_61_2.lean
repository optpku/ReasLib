/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.OverField
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 42.61.2: for a field `k`, a scheme `X` locally of finite type over `k`, and
`p : ℤ`, degree-`p` bivariant classes for `X ⟶ Spec k` are canonically identified with
`CH_{-p}(X)`. -/

