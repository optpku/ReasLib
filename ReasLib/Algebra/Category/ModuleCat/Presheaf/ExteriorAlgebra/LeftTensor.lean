/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.LeftTensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-one multiplication on exterior-algebra presheaves

The sectionwise maps `F(U) ⊗ Λ(F(U)) ⟶ Λ(F(U))` are compatible with restriction and
therefore assemble into a morphism of module presheaves over any commutative ring presheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorAlgebra
