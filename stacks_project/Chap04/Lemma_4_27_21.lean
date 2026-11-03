/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Saturation
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory
namespace MorphismProperty

universe v u

variable {C : Type u} [Category.{v} C]
variable (S : MorphismProperty C)

/- Lemma 4.27.21 (1): saturation is the closure operator defined by the canonical localization. -/

section

variable [S.HasLeftCalculusOfFractions] [S.HasRightCalculusOfFractions]
variable {X Y : C} (f : X ⟶ Y)

/- Lemma 4.27.21 (2): membership has the two-sided description under both calculi of fractions. -/

end

section

variable [S.HasLeftCalculusOfFractions]

/- Lemma 4.27.21 (3): the left calculus of fractions passes to saturation. -/

end

section

variable [S.HasRightCalculusOfFractions]

/- Lemma 4.27.21 (4): the right calculus of fractions passes to saturation. -/

end

/- Lemma 4.27.21 (5): saturation satisfies the saturation axiom. -/

section

variable [S.HasLeftCalculusOfFractions] [S.HasRightCalculusOfFractions]

/- Lemma 4.27.21 (6): saturated multiplicative systems are exactly the fixed points. -/

end

section

variable [S.HasLeftCalculusOfFractions] [S.HasRightCalculusOfFractions]
variable (T : MorphismProperty C)
variable [T.HasLeftCalculusOfFractions] [T.HasRightCalculusOfFractions]
variable [T.HasSaturationAxiom]

/- Lemma 4.27.21 (7): saturation is minimal among saturated multiplicative systems. -/

end

end MorphismProperty
end CategoryTheory
