/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.FirstOrder
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.Truncation
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.ZerothOrder
public import ReasLib.Algebra.Module.PrincipalParts.FirstOrder.Truncation
import Mathlib.Tactic.CrossRefAttribute

/-!
# First-order presheaf projection as truncation

The projection in the first principal-parts sequence agrees with truncation to order zero and the
canonical identification of zeroth principal parts.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts.FirstOrder

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

end PresheafOfModules.PrincipalParts.FirstOrder
