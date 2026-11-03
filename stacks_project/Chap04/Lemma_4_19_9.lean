/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.Colimits
import StacksCheckRecall

@[expose] public section

universe v vI uI

namespace CategoryTheory.Limits

variable {I : Type uI} [Category.{vI} I] [Small.{v} I] [HasSpanCocones I]
variable (hMap : ∀ ⦃X Y : I⦄ (f g : X ⟶ Y),
  ∃ (Z : I) (h : Y ⟶ Z), f ≫ h = g ≫ h)

/- Lemma 4.19.9 (1): under the source's span and parallel-pair cocone hypotheses, Type-valued
colimits preserve finite connected limits. -/

/- Lemma 4.19.9 (2): under the same hypotheses, Type-valued colimits preserve pullbacks. -/

/- Lemma 4.19.9 (3): under the same hypotheses, Type-valued colimits preserve equalizers. -/

end CategoryTheory.Limits
