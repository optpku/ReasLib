/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Rigidified.PushforwardLine

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 44.6.2: for a smooth projective curve `X` over a field with section `σ`, the
subfunctor of rigidified Picard classes whose derived pushforward is a rank-one vector bundle in
degree `0` has inclusion representable by open immersions. -/

