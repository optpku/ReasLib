/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Pullback
import StacksCheckRecall

/-!
# Fibre products of formal algebraic spaces

The sheaf fibre product of formal algebraic spaces over a sheaf whose
diagonal is representable by algebraic spaces is again a formal algebraic
space.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ChosenBigFppfSite

universe u v

/- Lemma 87.15.2: Let `S` be a scheme. Let `X`, `Y` be formal algebraic spaces
over `S` and let `Z` be a sheaf whose diagonal is representable by algebraic
spaces. Let `X ⟶ Z` and `Y ⟶ Z` be maps of sheaves. Then the sheaf fibre
product `pullback f g` is a formal algebraic space. -/

/- The apex of an `IsPullback` square of morphisms of sheaves into a sheaf
whose diagonal is representable by algebraic spaces is a formal algebraic
space when the two sources are. -/

