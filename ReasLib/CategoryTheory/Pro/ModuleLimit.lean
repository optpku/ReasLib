/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.CategoryTheory.Pro.HomColimit
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits

/-!
# Module-valued realization of presented pro-morphisms

A compatible family in the source limit evaluates every Hom-colimit class.
Precomposition by the actual pro-morphism and evaluation on target identity
classes then gives the target family. No representative of a pro-morphism is
chosen, and no realization functor is supplied as an input.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u w

namespace CategoryTheory.Pro.ModuleLimit

variable {k : Type u} [Field k] {C : Type w} [Category.{u + 1} C]
variable (H : C ⥤ ModuleCat.{u} k)

/-- The module functor with its underlying carrier lifted to the Hom universe
of C, so it can be evaluated on Hom-colimit classes without a smallness cast. -/
def carrierFunctor : C ⥤ Type (u + 1) :=
  H ⋙ forget (ModuleCat.{u} k) ⋙ uliftFunctor.{u + 1, u}

end CategoryTheory.Pro.ModuleLimit
