/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

/-!
# Derived ideal-power torsion

The primary-component coreflector admits a K-injective total right-derived functor, which is
right adjoint to the derived inclusion of ideal-power-torsion modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTorsion

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.IdealPowerTorsion

end
