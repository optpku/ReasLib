/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.AbsoluteNoetherianApproximation.Proper
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 32.13.3: let `f : X ⟶ S` be a proper morphism with `S` quasi-compact and
quasi-separated. Then `f` is the limit of an inverse system of proper morphisms
`X_i ⟶ S_i` with affine source and base transition morphisms and each `S_i` of finite type
over `ℤ`. -/

