/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Principal.Pushforward

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

universe u

/- Lemma 82.14.1: In Situation 82.2.1 let `X`, `Y / B` be good. Assume `X`, `Y`
are integral and `n = dim_δ(X) = dim_δ(Y)`. Let `p : X ⟶ Y` be a dominant proper
morphism. Let `φ ∈ (RationalFunction X)ˣ`. Set `g = Nm_{R(X)/R(Y)}(φ)`, the
image of `φ` under `inducedRationalFunctionNorm p`. Then `p_* div(φ) = div(g)`. -/

