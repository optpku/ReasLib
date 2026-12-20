/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.RingTheory.DualNumberPair

/-!
# The pushout diagram for two dual-number thickenings

For a commutative ring `R`, the coefficient projection of the dual-number ring
induces a closed immersion from `Spec R` into the dual-number spectrum. The maps
`DualNumberPair.inl` and `DualNumberPair.inr` come from the two projections of the
ring with two square-zero directions. They give the maps from the two copies of the
dual-number thickening to the spectrum of the fiber product ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DualNumberPair

variable (R : Type u) [CommRing R]

noncomputable section

/-- The morphism from `Spec R` to `Spec (DualNumber R)` induced by the
coefficient projection of the dual-number algebra. -/
def fromClosedPoint :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

/-- The spectrum morphism induced by the first projection of `DualNumberPair R`. -/
def inl :
    Spec (CommRingCat.of (DualNumber R)) ⟶ Spec (CommRingCat.of (DualNumberPair R)) :=
  Spec.map (CommRingCat.ofHom (projFst R).toRingHom)

/-- The spectrum morphism induced by the second projection of `DualNumberPair R`. -/
def inr :
    Spec (CommRingCat.of (DualNumber R)) ⟶ Spec (CommRingCat.of (DualNumberPair R)) :=
  Spec.map (CommRingCat.ofHom (projSnd R).toRingHom)

end

end DualNumberPair
