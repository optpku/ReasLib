/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product

/-!
# Relative affine spaces over schemes and algebraic spaces

Finite-dimensional affine spaces over a scheme over `S` form objects of `Over S`
with their canonical relative projections.
Relative affine space over an algebraic space is its product with affine space over
the base scheme, realized through functors of points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Affine `n`-space over a scheme `V` over `S`, viewed as an object of `Over S`. -/
def affineSpaceOver {S : Scheme.{u}} (V : Over S) (n : ℕ) : Over S :=
  Over.mk ((𝔸(ULift.{u} (Fin n); V.left) ↘ V.left) ≫ V.hom)

namespace affineSpaceOver

/-- The relative projection `𝔸(n; V) ⟶ V` in `Over S`. -/
def proj {S : Scheme.{u}} (V : Over S) (n : ℕ) : affineSpaceOver V n ⟶ V :=
  Over.homMk (𝔸(ULift.{u} (Fin n); V.left) ↘ V.left)

end affineSpaceOver

/-- Affine `n`-space over a scheme `S`, viewed as an algebraic space over `S`. -/
def affineOfScheme (n : Type u) (S : Scheme.{u}) : AlgebraicSpace S :=
  ofOver (Over.mk (AlgebraicGeometry.AffineSpace n S ↘ S))

namespace AffineSpace

end AffineSpace

end AlgebraicGeometry.AlgebraicSpace
