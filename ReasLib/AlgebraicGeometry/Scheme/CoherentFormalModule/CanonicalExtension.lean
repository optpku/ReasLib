/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Sections
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.CategoryTheory.Pro.Presentation
public import Mathlib.CategoryTheory.EssentialImage

/-!
# The pro-quasicoherent module of sections

Let `U` be the open subscheme in an affine algebraization setup with ambient
scheme `X = Spec A`. For a coherent formal module on `U` with stages `Fₙ`,
`sectionsProObject` takes the global sections `H⁰(U, Fₙ)` at each stage and
forms the associated quasicoherent modules on `X`. Their inverse system
represents a pro-object in `QCoh X`.
-/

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
