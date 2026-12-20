/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree

/-!
# Locally bounded finite locally free representatives of derived morphisms

This file records when a morphism of derived modules is represented by a morphism between
locally bounded, termwise finite locally free cochain complexes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism

variable {X : RingedSpace.{u}}

/-- The morphism property of derived maps represented by a cochain map between locally bounded,
termwise finite locally free complexes. -/
def locallyBoundedFiniteLocallyFree : MorphismProperty (ModuleDerived X) :=
  fun E₁ E₂ α ↦ ∃ (K₁ K₂ : CochainComplex X.Modules ℤ) (a : K₁ ⟶ K₂)
    (e₁ : DerivedCategory.Q.obj K₁ ≅ E₁) (e₂ : DerivedCategory.Q.obj K₂ ≅ E₂),
      α = e₁.inv ≫ DerivedCategory.Q.map a ≫ e₂.hom ∧
        CochainComplex.IsLocallyBoundedAbove K₁ ∧
        CochainComplex.IsLocallyBoundedBelow K₁ ∧
        CochainComplex.IsLocallyBoundedAbove K₂ ∧
        CochainComplex.IsLocallyBoundedBelow K₂ ∧
        ∀ i : ℤ,
          (SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) :
              ObjectProperty X.Modules) (K₁.X i) ∧
            (SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) :
              ObjectProperty X.Modules) (K₂.X i)

/-- A derived morphism has a locally bounded finite locally free representative when it belongs
to `locallyBoundedFiniteLocallyFree`. -/
abbrev HasLocallyBoundedFiniteLocallyFree
    {E₁ E₂ : ModuleDerived X} (α : E₁ ⟶ E₂) : Prop :=
  locallyBoundedFiniteLocallyFree α

namespace HasLocallyBoundedFiniteLocallyFree

end HasLocallyBoundedFiniteLocallyFree

end AlgebraicGeometry.RingedSpace.ModuleDerived.Morphism
