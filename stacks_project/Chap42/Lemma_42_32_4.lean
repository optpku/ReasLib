/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.LineBundle.ZeroSection
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle.ZeroSection

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 42.32.4 (1): the zero section of the line bundle associated to `ℒ` is identified
with the zero scheme of a regular section of the pulled-back inverse line bundle. -/

/- Lemma 42.32.4 (2): proper pushforward along the zero section preserves degree. -/

/- Lemma 42.32.4 (3): the zero section has a Cartier--Gysin pullback from degree `k + 1`
on the total space to degree `k` on the base. -/

/- Lemma 42.32.4 (4): Gysin pullback along the zero section is a left inverse to flat
pullback along the associated line-bundle projection. -/

/- Lemma 42.32.4 (5): zero-section pushforward is the negative of flat pullback after
capping with the first Chern class of `ℒ`. -/

/- Lemma 42.32.4 (6): the self-intersection of the zero section is capping with the
negative first Chern class of `ℒ`. -/

