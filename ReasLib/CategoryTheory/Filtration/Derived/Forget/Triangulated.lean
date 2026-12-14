/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Forget
public import ReasLib.CategoryTheory.Filtration.Derived.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated structure on the finite derived forgetful functor

This leaf adds shift and exactness infrastructure to the localization lift from
`Derived.Forget`.  Keeping it separate lets clients use the underlying functor and its
factorization without importing the Verdier enhancement of the finite filtered derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory C]

namespace Forget

namespace FacIso

end FacIso

end Forget

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
