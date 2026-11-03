/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AffineMorphism
import StacksCheckRecall

/-!
# Lemma 87.19.7

A morphism of affine formal algebraic spaces that is representable by
algebraic spaces is representable by schemes and affine.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

open AlgebraicGeometry

/- Lemma 87.19.7: Let `S` be a scheme. A morphism `f : X ⟶ Y` of affine
formal algebraic spaces that is representable by algebraic spaces is
representable by schemes and affine. -/

