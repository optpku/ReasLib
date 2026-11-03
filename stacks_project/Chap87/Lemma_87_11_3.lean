/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Representable
import StacksCheckRecall

/-!
# Lemma 87.11.3

A morphism from an algebraic space over `S` to a formal algebraic space over
`S` is representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

/- Lemma 87.11.3: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism from an
algebraic space over `S` to a formal algebraic space over `S`. Then `f` is
representable by algebraic spaces. -/

