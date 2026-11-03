/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstHigher
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstHigher.Localization
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u

/- The first Milnor higher Chow group `CH^M_k(X, 1)` is the middle homology of the primed
Milnor complex of Remark 42.27.2, using the presentation of ordinary Chow groups in
Remark 42.19.2. The superscript `M` distinguishes these groups from Bloch's higher Chow groups.
The base and relative dimension function are those of Situation 42.7.1. -/

/- For an open subscheme `U` and its reduced closed complement `Y`, the primed locally finite
Milnor coefficient sequences in degrees two, one, and zero are split short exact.
The morphisms `FirstHigher.milnorComplexClosedPushforward` and
`FirstHigher.milnorComplexOpenPullback` express compatibility with both boundaries. -/

/- Remark 42.27.3: applying the snake lemma (Homology, Lemma 12.13.6) to the compatible
split short exact coefficient sequences gives
`CH^M_k(Y, 1) ⟶ CH^M_k(X, 1) ⟶ CH^M_k(U, 1) ⟶ CH_k(Y) ⟶ CH_k(X) ⟶ CH_k(U) ⟶ 0`,
extending the canonical localization sequence of Lemma 42.19.3.
The source also discusses defining flat pullback and proper pushforward with further work;
that final sentence is prospective and asserts no such additional construction here. -/

