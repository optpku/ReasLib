/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelDiagram.Crystal.CardinalGeneration
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 78.14.1: if every morphism of a set-theoretic pre-relation diagram of schemes is
flat, there exists an infinite cardinal `κ` such that every object of `CQC(X)` is the directed
colimit of its `κ`-generated submodules. -/

