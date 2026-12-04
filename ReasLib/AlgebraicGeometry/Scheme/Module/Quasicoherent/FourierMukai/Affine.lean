/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.Naturality

/-!
# Affine projections in Fourier–Mukai constructions

If `X` is affine, the projection `X ×_{R} Y ⟶ Y` of schemes over
`Spec R` is affine. The instance `isAffineHom_pullback_snd` obtains this
by base-changing the affine structure morphism of `X`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))

/-- If `X` is affine, then the second projection of `Limits.pullback x y` is an
affine morphism. -/
instance isAffineHom_pullback_snd [IsAffine X] :
    IsAffineHom (Limits.pullback.snd x y) := by
  letI : MorphismProperty.IsStableUnderBaseChange
      (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback x y) (isAffineHom_of_isAffine x)

end AlgebraicGeometry.Scheme.QCoh
