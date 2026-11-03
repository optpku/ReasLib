/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.PresheafFiber

/-!
# Maps between presheaf fibers

A natural transformation between set-valued functors induces a natural map
between their presheaf fiber functors.  This is the functoriality of the
colimit presentation used by `Functor.presheafFiber`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w

noncomputable section

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C]
variable {p q : C ⥤ Type w}
variable [HasColimitsOfShape p.Elementsᵒᵖ (Type w)]
variable [HasColimitsOfShape q.Elementsᵒᵖ (Type w)]

end CategoryTheory.NatTrans
