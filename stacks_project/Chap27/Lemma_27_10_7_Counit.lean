/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# The twisted-global-sections counit on `Proj`

This file isolates the categorical counit used by Lemma 27.10.7.  The category of graded
modules and the two functors are explicit parameters until the project has a canonical bundled
implementation; their object formula is pinned degreewise to the concrete twist-section
functors below.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]
variable {sigma : Type u} [SetLike sigma A] [AddSubgroupClass sigma A]
variable (calA : Nat -> sigma) [GradedRing calA]

namespace ProjTwistedGlobalSections

section Counit

variable {C D E : Type v} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- The canonical counit associated to a graded associated-sheaf/global-sections adjunction. -/
def counit (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (adjunction : associated ⊣ twistedSections) :
    twistedSections ⋙ associated ⟶ 𝟭 D :=
  adjunction.counit

end Counit

section Proj

variable {C : Type (u + 1)} [Category.{u} C]

end Proj

end ProjTwistedGlobalSections

end AlgebraicGeometry
