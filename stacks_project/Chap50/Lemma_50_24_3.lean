/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PoincareDuality.Forms

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

/- Lemma 50.24.3 (1): in Situation 50.24.1, there exists a trace on the shifted
top relative forms whose complementary-degree cup-product pairings are perfect. -/

/- Lemma 50.24.3 (2): any two perfect traces differ by precomposition with
multiplication by a unit of `Γ(X, ⊤)`. -/

