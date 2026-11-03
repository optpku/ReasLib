/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.23.9 (1): in Situation 70.23.1, a cartesian square of algebraic
spaces quasi-separated and of finite type over B, each equipped with a
70.23.2.1 good diagram and the corresponding Lemma 70.23.4 limit system and
descended inverse-system morphisms, is eventually stagewise commutative, and
the comparison (q_i, p_i) is a closed immersion into the stagewise fibre
product. -/

/- Lemma 70.23.9 (2): if in addition a and b are flat and of finite
presentation, then the comparison (q_i, p_i) is eventually an isomorphism. -/

