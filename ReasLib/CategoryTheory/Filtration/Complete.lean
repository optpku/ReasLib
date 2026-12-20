/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Filtration.Object
public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Subobject.Quotient

/-!
# Complete Filtrations

A decreasing filtration is complete if the ambient object is the inverse limit of its
quotient system `A / F^p A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

namespace DecreasingFiltration

variable {A : C}

/-- The quotient object `A / F^p A`. -/
abbrev quotientObj (F : DecreasingFiltration A) (p : ℤ) : C :=
  cokernel (F.stage p).arrow

end DecreasingFiltration

end CategoryTheory
