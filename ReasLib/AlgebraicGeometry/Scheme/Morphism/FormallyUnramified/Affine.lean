/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Formal unramifiedness for affine schemes

A morphism between affine schemes is formally unramified exactly when its induced
ring homomorphism on global sections is formally unramified. This is the affine
specialization of the local ring-map criterion.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace FormallyUnramified

/-- A formally unramified morphism between affine schemes is characterized by the
formally unramified map induced on global sections. -/
theorem iff_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [IsAffine S] :
    AlgebraicGeometry.FormallyUnramified f ↔ f.appTop.hom.FormallyUnramified :=
  HasRingHomProperty.iff_of_isAffine

end FormallyUnramified

end AlgebraicGeometry
