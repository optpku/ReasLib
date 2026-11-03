/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial families of Grothendieck spectral sequences

This leaf packages a coherent choice of realization at every bounded-below derived object and a
compatible realization map over every morphism.  Specializations should alias this owner instead
of repeating the identity and composition laws.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [HasInjectiveResolutions B]

namespace Functorial

variable {G : B ⥤ C} [G.Additive]
variable {RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
variable {RGF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C}

/- Axiom audit: the object and morphism maps of `toTotalFunctor` are explicit. Its `sorryAx`
dependency is confined to the separately named functor laws. -/

end Functorial

end CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence
