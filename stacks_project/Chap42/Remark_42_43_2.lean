/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Tower
public import ReasLib.AlgebraicGeometry.ChowGroup.SplittingPrinciple.ProjectiveBundle

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Remark 42.43.2 (1): the splitting morphism can be chosen as an explicit finite tower of
projective bundles of finite locally free modules of positive constant rank. -/

/- Remark 42.43.2 (2): for an explicit projective-bundle tower `π : P ⟶ X`, there
are invertible modules whose iterated first-Chern cap splits flat pullback by proper
pushforward in every Chow degree. -/

