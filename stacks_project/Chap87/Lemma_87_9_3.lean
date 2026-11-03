/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening
import StacksCheckRecall

/-!
# Lemma 87.9.3

Each stage map of a directed affine thickening presentation of an affine
formal algebraic space is representable and a thickening in the relative
representable-property sense.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

open AlgebraicGeometry

/- Lemma 87.9.3. Every stage map of a directed affine thickening presentation
of an affine formal algebraic space is representable and a thickening. -/

