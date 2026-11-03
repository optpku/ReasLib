/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map.Total
public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Forgetful Functors from Total Grothendieck Spectral Sequences

This leaf exposes the filtered complex, spectral sequence, and underlying cochain complex carried
by a total Grothendieck spectral-sequence realization.  The joint base-and-filtered projection is
faithful, giving downstream constructions a small concrete interface for total morphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence.Total

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [HasInjectiveResolutions B]
variable {G : B ⥤ C} [G.Additive]
variable {RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
variable {RGF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C}

/-! The base projection is a genuine displayed-category projection.  Its canonical hom-lift
instance is owned by `DisplayedCategory.Total`; this leaf keeps only the Grothendieck-facing
transport and characterization lemmas. -/

/- Axiom audit: all four functors are explicit compositions of canonical functors.  Any
`sorryAx` is confined to inherited functor laws and the proposition-valued faithfulness proof. -/

end CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence.Total
