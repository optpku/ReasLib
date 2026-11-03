/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication on exterior-algebra presheaves

Objectwise exterior-algebra multiplication commutes with restriction and therefore assembles into
a morphism from the pointwise tensor square of the exterior-algebra presheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorAlgebra
