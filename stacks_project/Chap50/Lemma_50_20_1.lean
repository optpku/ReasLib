/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PoincareDuality.Hodge

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

/- Lemma 50.20.1: a nonempty smooth proper equidimensional `k`-scheme of
dimension `d` admits a trace on its shifted top forms whose complementary Hodge
cup-product pairings are perfect. -/

/- Uniqueness of Hodge Poincaré traces: any two perfect traces on a nonempty
smooth proper equidimensional `k`-scheme of dimension `d` differ by
precomposition with a unit of `Γ(X.left, ⊤)`. -/

