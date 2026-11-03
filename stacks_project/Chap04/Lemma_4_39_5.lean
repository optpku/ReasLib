/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Setoids.Equivalence
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Comparison
import StacksCheckRecall

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y : BasedCategory.{vS, uS} C}
variable (e : X ≌ Y) [Functor.IsDiscreteFibration Y.p]
variable (U : C)
variable (Z : FiberedCategoryOver.Setoids C)

/- Lemma 4.39.5 (1): a category equivalent over the base to one fibred in sets is fibred in
setoids. -/

/- Lemma 4.39.5 (2): an equivalence to a discrete fibration induces a bijection from fibrewise
isomorphism classes to target-fibre objects. -/

/- The reusable data form of (2) packages the forward map and its explicit inverse. -/

/- Lemma 4.39.5 (3): the canonical comparison with the associated category fibred in sets is an
equivalence over the base. -/

end CategoryTheory
