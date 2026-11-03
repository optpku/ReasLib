/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior algebras and restriction to a slice category

The sectionwise exterior-algebra presheaf commutes with precomposition by the forgetful functor
from a slice.  The comparison is not definitionally the identity: module-presheaf pushforward
retains a restriction of scalars along the identity ring morphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C)

end PresheafOfModules.ExteriorAlgebra
