/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zeroth symmetric powers of module presheaves

The sectionwise zeroth symmetric-power isomorphisms assemble into a canonical
isomorphism with the tensor-unit presheaf.  The existing symmetric unit is
retained as the inverse component.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.SymmetricPower
