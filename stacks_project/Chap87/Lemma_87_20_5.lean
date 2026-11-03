/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Noetherian
import StacksCheckRecall

/-!
# Lemma 87.20.5

A representable-by-algebraic-spaces morphism of affine formal algebraic spaces
that is surjective, flat, and locally of finite type transfers the Noetherian
type in both directions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 87.20.5: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
affine formal algebraic spaces which is representable by algebraic spaces,
surjective, flat, and (locally) of finite type. Then `X` is Noetherian if and
only if `Y` is Noetherian. -/

end AlgebraicGeometry
