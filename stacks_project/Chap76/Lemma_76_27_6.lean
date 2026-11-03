/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

/- Lemma 76.27.6 (1): Gorensteinness at a point ascends along a locally
finite-type base change when the original morphism has locally Noetherian fibres. -/

/- Lemma 76.27.6 (2): Gorensteinness descends from a base change at a point
where the original morphism is flat. -/

/- Lemma 76.27.6 (3): Gorensteinness descends from a base change when the base
morphism is flat at the image of the chosen point. -/

