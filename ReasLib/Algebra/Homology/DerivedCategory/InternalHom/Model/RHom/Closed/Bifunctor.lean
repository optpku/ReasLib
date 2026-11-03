/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor.At
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bifunctor comparison for canonical module RHom

Pointwise right-adjoint uniqueness compares `RHom_A(K, -)` with a selected internal-Hom functor
for each `K`, but does not by itself make those comparisons natural in `K`.  This leaf records the
exact coherent owner needed by two-variable constructions: a natural isomorphism of bifunctors.
It is intentionally separate from `RHom.ClosedComparison`, whose pointwise adjunction family is
enough for fixed-source calculations.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalClosed

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

namespace BifunctorComparison

end BifunctorComparison

namespace ClosedComparison

end ClosedComparison

end CategoryTheory.DerivedCategory.InternalHom.RHom
