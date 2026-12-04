/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition

/-!
# Imports for commutation of bivariant classes

This module re-exports the composition module for bivariant classes.
The exported material includes component restriction, reindexing of relative
Chow groups, and the local finite-type property of the projection from a
base change to the original source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

namespace Commute

end Commute

end AlgebraicGeometry.BivariantClass
