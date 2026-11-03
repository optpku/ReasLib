/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Bicategorical
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Modification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting full-subbicategory cospan transformations

Computational bridges from selected cospan transformations and modifications to their based counterparts.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans
open scoped CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {X Y S : P.FullSubbicategory}

section Functoriality

variable {X₁ Y₁ S₁ X₂ Y₂ S₂ : P.FullSubbicategory}
variable {F₁ : X₁ ⟶ S₁} {G₁ : Y₁ ⟶ S₁}
variable {F₂ : X₂ ⟶ S₂} {G₂ : Y₂ ⟶ S₂}

namespace CospanTransform.forget

end CospanTransform.forget

end Functoriality

end TwoFibreProduct

end CategoryTheory
