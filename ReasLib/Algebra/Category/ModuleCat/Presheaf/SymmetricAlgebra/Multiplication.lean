/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra.Multiplication
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication on symmetric-algebra presheaves

The unit and multiplication of the sectionwise symmetric algebras commute with restriction and
therefore assemble into morphisms of module presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricAlgebra

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.SymmetricAlgebra
