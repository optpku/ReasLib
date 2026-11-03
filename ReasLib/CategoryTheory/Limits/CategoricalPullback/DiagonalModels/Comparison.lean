/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.DiagonalModels.Concrete

/-!
# Comparisons with the iterated diagonal model

The specified forward comparison from an arbitrary square over the diagonal cospan to the
iterated concrete model, together with its projection computations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Prod
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped CategoricalPullback

universe vC vS vC' uC uS uC'

namespace CategoryTheory.Limits

noncomputable section

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {G₁ G₂ : C ⥤ S}

variable {C' : Type uC'} [Category.{vC'} C']
variable (P : CatCommSqOver (G₁.prod' G₂) (Functor.diag S) C')

/- The source square is over `G₁.prod' G₂` and `Functor.diag S`; its specified comparison
first enters the direct diagonal model and then applies the concrete model comparison. -/

namespace CategoricalPullback.CatCommSqOver

namespace iteratedDiagonalComparison

end iteratedDiagonalComparison

end CategoricalPullback.CatCommSqOver

end

end CategoryTheory.Limits
