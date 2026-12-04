/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement

/-!
# Imports for open complement inclusions

This module re-exports the open complement interface for algebraic spaces. For a morphism
into an algebraic space with a closed subset, the pullback of the open complement inclusion
gives the inverse image open subspace and its projection to the original complement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.openComplementAlong

end AlgebraicGeometry.AlgebraicSpace.openComplementAlong

