/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.MapArrow.Construction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory

/-!
# Forgetting fibred pseudo-comma squares

The forgetful pseudofunctor from fibred categories to based categories acts
on pseudo-comma arrows through the neutral `Pseudofunctor.mapArrow`
construction.  This leaf owns only that specialization; all generic square
and coherence data remain in the bicategorical comma library.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.RelativeInertia.pseudoComma

end CategoryTheory
