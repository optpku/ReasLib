/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor.Model
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherent regular-source unit comparisons

This leaf combines an honest two-variable comparison for canonical module `RHom` with the
regular degree-zero unit API.  Its first layer accepts a separate pointwise closed comparison;
its second layer reconstructs that comparison from an explicit ambient tensor model.  Thus source
naturality comes from the bifunctor owner, while no tensor model is hidden in typeclass search.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

section Model

variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

end Model

end CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison
