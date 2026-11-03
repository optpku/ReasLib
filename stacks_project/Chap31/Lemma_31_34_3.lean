/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Blowup.Extension

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 31.34.3: let `X` be a quasi-compact and quasi-separated scheme, let `U, V ⊆ X` be
quasi-compact open subschemes, and let `b : V' ⟶ V` be a `(U ∩ V)`-admissible blowup. Then
there exists a `U`-admissible blowup `π : X' ⟶ X` whose restriction to `V` is isomorphic to
`b` over `V`. -/

