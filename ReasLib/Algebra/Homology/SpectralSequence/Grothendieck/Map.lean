/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Basic

/-!
# Morphisms of Grothendieck Spectral Sequences

This leaf records the maps induced by a morphism of bounded-below derived objects.  Compatibility
with the filtered-complex association is separated from the page-two and abutment squares, so
each part can be reused independently.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [HasInjectiveResolutions B]

/-- The morphism on the `(p, q)` page-two targets induced by a morphism of derived objects. -/
@[stacks 015N "Grothendieck spectral-sequence naturality"]
noncomputable abbrev pageTwoMap
    (G : B ⥤ C) [G.Additive] (RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    {X Y : DerivedCategory.Plus A} (f : X ⟶ Y) (p : ℕ) (q : ℤ) :
    pageTwo G RF X p q ⟶ pageTwo G RF Y p q :=
  (pageTwoFunctor G RF p q).map f

/-- The morphism on degree-`n` abutment targets induced by a morphism of derived objects. -/
@[stacks 015N "Grothendieck spectral-sequence naturality"]
noncomputable abbrev abutmentMap
    (RGF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C)
    {X Y : DerivedCategory.Plus A} (f : X ⟶ Y) (n : ℤ) :
    abutment RGF X n ⟶ abutment RGF Y n :=
  (abutmentFunctor RGF n).map f

namespace SpectralSequence

namespace Map

end Map

end SpectralSequence

end CategoryTheory.Functor.RightDerived.Grothendieck
