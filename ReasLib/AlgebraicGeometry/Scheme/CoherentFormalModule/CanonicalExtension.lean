/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Sections
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ProRealization
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.EssentialImage

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The pro-quasicoherent module on `S.X` represented by the inverse system
`n ↦ (H⁰(S.U, Fₙ))̃`. -/
noncomputable def sectionsProObject (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) : Pro (QCoh S.X) :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj
    (sectionsSystem S F ⋙
      (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor)

end AlgebraicGeometry.Scheme.CoherentFormalModules
