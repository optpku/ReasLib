/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.Morphism

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism

-- Explicit argument mode prevents implicit lambdas from consuming the morphism-property binders.
#check (@AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism.locallyBoundedFiniteLocallyFree :
    ∀ {X : RingedSpace.{u}}, MorphismProperty (ModuleDerived X))

#check (AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism.HasLocallyBoundedFiniteLocallyFree :
    ∀ {X : RingedSpace.{u}} {E₁ E₂ : ModuleDerived X} (α : E₁ ⟶ E₂), Prop)

end AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism
