/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin.MeromorphicSection
import StacksCheckRecall

/-!
# Gysin of a meromorphic divisor versus first Chern class on a Cartier divisor

On a good integral algebraic space, Gysin pullback of `div_N(t)` along an
effective Cartier divisor equals first-Chern cap of `N` restricted to the
zero scheme of the canonical section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Hom

/- Lemma 82.23.1: Gysin pullback of a meromorphic divisor equals first-Chern
cap with the fundamental cycle of the effective Cartier divisor. -/

