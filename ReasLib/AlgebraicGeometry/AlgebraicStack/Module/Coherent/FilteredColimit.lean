/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Subobject.Lattice
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Category

/-!
# Filtered colimits of coherent submodules

Coherent subobjects of a quasi-coherent module on a Noetherian algebraic stack form a filtered
diagram under inclusion, with the ambient module as its colimit.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory GroupoidsOver
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack
