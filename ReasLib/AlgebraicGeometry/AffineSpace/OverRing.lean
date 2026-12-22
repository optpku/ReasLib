/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.Data.Fin.Lift

/-!
# Affine space of finite dimension over a ring

For affine charts and relative cycles, the base is the spectrum of the
coefficient ring and the coordinate indices live in the same universe.
-/

@[expose] public section

open AlgebraicGeometry Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Affine space of dimension `n` over the spectrum of a commutative ring. -/
abbrev affineSpaceOfRing (n : ℕ) (R : Type u) [CommRing R] : Scheme.{u} :=
  𝔸(Fin.Lift.{u} n; Spec (CommRingCat.of R))

/-- A finite-dimensional affine space over a Noetherian ring is locally Noetherian. -/
instance isLocallyNoetherian_affineSpaceOfRing (n : ℕ) (R : Type u)
    [CommRing R] [IsNoetherianRing R] : IsLocallyNoetherian (affineSpaceOfRing n R) :=
  LocallyOfFiniteType.isLocallyNoetherian (affineSpaceOfRing n R ↘ Spec (.of R))

end AlgebraicGeometry.Scheme
