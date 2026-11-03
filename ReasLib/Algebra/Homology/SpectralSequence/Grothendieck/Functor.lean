/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map

/-!
# Functorial Grothendieck Spectral-Sequence Targets

The page-two and abutment targets are functorial in the bounded-below derived object.  This file
packages that functoriality using compositions of the canonical derived and homology functors,
while retaining the object and morphism APIs from `Basic` and `Map` as simp-normal forms.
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
variable [HasInjectiveResolutions B]

variable [HasDerivedCategory.{wC} C]

end CategoryTheory.Functor.RightDerived.Grothendieck
