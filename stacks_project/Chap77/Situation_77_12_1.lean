/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Pushforward
import stacks_project.Chap77.Situation_77_12_1_FormalSystem

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Situation 77.12.1: `A_lim` realizes `A = lim Aₙ`, the transition maps of `A`
are surjective with locally nilpotent kernels, and `toBase X` is separated
and of finite presentation. Each `Xn n` is the pullback of `X` to
`stageSpec A_lim n` and is a closed subspace of `X`. The finitely presented
modules `ℱ n` are flat and have proper support over `stageSpec A_lim n`;
pulling back `ℱ (n + 1)` to `Xn n` along `i n` gives the isomorphism `φ n` to
`ℱ n`. -/

