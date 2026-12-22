/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The square map on the affine line

For a field `k`, `squareMap` is the endomorphism of the affine line over
`Spec k` that pulls its coordinate `x` back to `x ^ 2`. On `k)-points it
sends each element to its square.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

/-- The endomorphism of the affine line over `Spec (.of k)` that squares its coordinate. -/
def squareMap (k : Type u) [Field k] :
    𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) :=
  homOfVector (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) fun i ↦
    coord (Spec (.of k)) i ^ 2

end AlgebraicGeometry.AffineSpace
