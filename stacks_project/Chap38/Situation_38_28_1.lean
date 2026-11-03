/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.FormalSystem

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/- Situation 38.28.1: `A_lim` realizes `A = lim Aₙ`, the transition maps of `A`
are surjective with locally nilpotent kernels, and `f : X ⟶ Spec A` is separated
and of finite presentation. Each `Xn n` is the pullback of `X` to
`Spec (A.obj (Opposite.op n))` and
is a closed subscheme of `X`. The finitely presented modules `ℱ n` are flat and
have proper support over `Spec (A.obj (Opposite.op n))`; pulling back `ℱ (n + 1)`
to `Xn n` along `i n` gives the isomorphism `φ n` to `ℱ n`. -/

