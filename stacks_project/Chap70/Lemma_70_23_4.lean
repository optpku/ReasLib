/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation
import StacksCheckRecall

/-!
# Lemma 70.23.4

A morphism of quasi-separated finite-type algebraic spaces over a directed
affine limit descends to the associated finite-type approximation systems on a
common tail, and any two such descents inducing the original morphism agree on a
sufficiently late tail.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.23.4 (1): in Situation 70.23.1, a morphism f : X ⟶ Y of algebraic
spaces quasi-separated and of finite type over B, together with good diagrams as
in 70.23.2.1 and the corresponding Lemma 70.23.3 limit descriptions, descends to
a morphism of inverse systems over (B_i) on a common tail with f = lim f_i. -/

/- Lemma 70.23.4 (2): any two morphisms of inverse systems over (B_i) on a common
tail that both induce f agree for all sufficiently late stages. -/

