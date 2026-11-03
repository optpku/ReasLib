/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RationalSingularity.SpecialFiberIdeal

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 54.9.3 (1): if the special fibre of a normal modification of a rational
surface singularity is an effective Cartier divisor with ideal sheaf `𝓘`, then the
global sections of `𝓘 ^ n`, viewed inside `Γ(X, ⊤)`, are the image of `𝔪 ^ n`. -/

/- Lemma 54.9.3 (2): under the same hypotheses, the first cohomology of every power
of the ideal sheaf of the special fibre vanishes. -/

