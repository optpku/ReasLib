/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Representable
import StacksCheckRecall

/-!
# Lemma 87.19.6

A sheaf map into a formal algebraic space that is representable by algebraic
spaces has formal algebraic space as its domain.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

/- Lemma 87.19.6: Let `S` be a scheme. Let `Y` be a formal algebraic space
over `S`. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which is
representable by algebraic spaces. Then `X` is a formal algebraic space. -/

