/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Diagonal
import StacksCheckRecall

/-!
# Lemma 87.15.5

The relative diagonal of a morphism of formal algebraic spaces is representable,
a monomorphism, locally quasi-finite, locally of finite type, and separated, as a
representable transformation of fppf sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite

universe u v

/- Lemma 87.15.5: The relative diagonal of a morphism of formal algebraic spaces
is representable, a monomorphism, locally quasi-finite, locally of finite type,
and separated. -/

