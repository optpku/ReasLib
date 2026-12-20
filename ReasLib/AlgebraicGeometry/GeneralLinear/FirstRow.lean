/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.Row

/-!
# The first row of a general linear matrix

The first row of an invertible `(n + 1) × (n + 1)` matrix defines canonical morphisms to
punctured affine `(n + 1)`-space and projective `n`-space. `GL₂ → 𝔸² ∖ {0} → ℙ¹` is the first
specialization.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GeneralLinear.FirstRow

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The comorphism from affine `(n + 1)`-space sending its coordinates to the first row of the
generic invertible matrix. -/
@[stacks 01KX "first-row coordinate comap"]
noncomputable abbrev coordinateComap :
    PuncturedAffineSpace.coordinateRing (ULift.{u} (Fin (n + 1))) R →ₐ[R]
      GeneralLinear.coordinateRing R (ULift.{u} (Fin (n + 1))) :=
  Row.coordinateComap R (ULift.{u} (Fin (n + 1))) (ULift.up 0)

/-- The morphism from `GL(n + 1)` to affine `(n + 1)`-space induced by the first row. -/
@[stacks 01KX "first-row affine morphism"]
noncomputable abbrev toAffineSpace :
    GeneralLinear.scheme R (ULift.{u} (Fin (n + 1))) ⟶
      PuncturedAffineSpace.affineSpace (ULift.{u} (Fin (n + 1))) R :=
  Row.toAffineSpace R (ULift.{u} (Fin (n + 1))) (ULift.up 0)

end AlgebraicGeometry.GeneralLinear.FirstRow
