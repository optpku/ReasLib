/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.FullyFaithful
import StacksCheckRecall

@[expose] public section

universe vC uC vD uD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/- Lemma 4.24.4 (1): a left adjoint is fully faithful exactly when its unit is invertible. -/

/- Lemma 4.24.4 (2): a right adjoint is fully faithful exactly when its counit is invertible. -/

/- Companion functor-isomorphism forms are available without reconstructing them from the unit
or counit. -/

end CategoryTheory.Adjunction
