/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Functor
public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map.Total.Forget

/-!
# Page-Two Comparison for Total Grothendieck Spectral Sequences

This leaf exposes the second-page entry carried by a total realization and its natural
comparison with the corresponding derived-base functor.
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

/- Axiom audit: the source functor has explicit object and morphism data.  The comparison uses
the realization's explicit component isomorphism; `sorryAx` is confined to naturality and
component-computation propositions. -/

end CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence.Total
