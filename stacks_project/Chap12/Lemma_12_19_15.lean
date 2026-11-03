/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict.Exact
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.ShortComplex

open FilteredObject FilteredObject.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex (FilteredObject C)}
variable (h₁ : S.X₁.IsFinite) (h₂ : S.X₂.IsFinite) (h₃ : S.X₃.IsFinite)
variable (hgr : (S.map associatedGradedFunctor).Exact)

/- Lemma 12.19.15 [05QH] (1): associated-graded exactness is exact in every degree. -/

/- Lemma 12.19.15 [05QH] (2): associated-graded exactness of finite filtrations implies exactness
on every filtration stage. -/

/- Lemma 12.19.15 [05QH] (3): associated-graded exactness of finite filtrations implies exactness
on every quotient by a filtration stage. -/

/- Lemma 12.19.15 [05QH] (4a): associated-graded exactness makes the first map strict. -/

/- Lemma 12.19.15 [05QH] (4b): associated-graded exactness makes the second map strict. -/

/- Lemma 12.19.15 [05QH] (5): the underlying short complex is exact. -/

end CategoryTheory.ShortComplex
