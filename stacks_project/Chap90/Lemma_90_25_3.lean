/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.KernelPair.Quotient
import StacksCheckRecall

/-!
# The canonical morphism from a kernel-pair presentation

A morphism `f : U ⟶ F` of categories cofibered in groupoids yields a fully faithful
morphism `[f] : [U/R] ⟶ F` over `C`, which is an equivalence if and only if `f` is
essentially surjective.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]
variable {U : C ⥤ Type (max v w)}
variable {F : CofiberedCategoryOver.Groupoids.{u, v, max u (max v w), v} C}

/- Lemma 90.25.3 (1): the canonical morphism `[f] : [U/R] ⟶ F` associated to a morphism
`f : U ⟶ F` of categories cofibered in groupoids, with kernel-pair groupoid
`ofMorphism f`, is fully faithful. -/

/- Lemma 90.25.3 (2): the canonical morphism `[f] : [U/R] ⟶ F` is an equivalence of
categories cofibered in groupoids if and only if `f : U ⟶ F` is essentially
surjective. -/

end CategoryTheory.GroupoidInFunctors
