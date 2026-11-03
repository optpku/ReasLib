/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FinitePresentation.FilteredColimit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 69.15.2: let `S` be a scheme. Let `f : X ⟶ Y` be an affine morphism of algebraic spaces
over `S` with `Y` Noetherian. Then every quasi-coherent `𝒪_X`-module is a filtered colimit of
finitely presented `𝒪_X`-modules. -/

