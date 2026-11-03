/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Diagonal
import StacksCheckRecall

/-!
# Lemma 87.9.2

The diagonal of an affine formal algebraic space is representable and a closed
immersion in the sense of a representable transformation of fppf sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

open AlgebraicGeometry

/- Lemma 87.9.2: The diagonal of an affine formal algebraic space is
representable and a closed immersion. -/

