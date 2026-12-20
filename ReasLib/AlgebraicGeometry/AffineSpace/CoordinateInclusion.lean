/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Coordinate inclusion of relative affine spaces

`AlgebraicGeometry.AffineSpace.standardInclusion` gives the morphism from relative
affine `m`-space to relative affine `(m + n)`-space over a scheme `S`. Its
coordinate functions are the source coordinates in the first `m` positions and zero
in the final `n` positions.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

/-- The standard inclusion of relative affine spaces that preserves the first `m`
coordinates and sets the final `n` coordinates to zero. -/
def standardInclusion (m n : ℕ) (S : Scheme.{u}) :
    𝔸(ULift.{u} (Fin m); S) ⟶ 𝔸(ULift.{u} (Fin (m + n)); S) :=
  homOfVector (𝔸(ULift.{u} (Fin m); S) ↘ S) fun i ↦
    (finSumFinEquiv.symm i.down).elim
      (fun j ↦ coord S (ULift.up j)) (fun _ ↦ 0)

end AlgebraicGeometry.AffineSpace
