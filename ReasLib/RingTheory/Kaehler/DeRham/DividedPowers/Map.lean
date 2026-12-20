/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# The semilinear map on Kähler differentials

For a tower of commutative rings `A → B → C`, the canonical map on relative
Kähler differentials sends `db` to the differential of the image of `b` in `C`.
`CrystallinePDDeRham.kaehlerMap` views this map as semilinear along `B → C`,
so multiplication by a scalar in `B` becomes multiplication by its image in `C`.
-/

@[expose] public section
open KaehlerDifferential.DeRham
universe u
namespace CrystallinePDDeRham

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable {J : Ideal B} {K : Ideal C} (δ : DividedPowers J) (ε : DividedPowers K)
variable (hDP : DividedPowers.IsDPMorphism δ ε (algebraMap B C))

/-- The canonical Kähler differential map, retaining the actual semilinear
scalar transport along the ring map. -/
noncomputable def kaehlerMap : Ω[B⁄A] →ₛₗ[algebraMap B C] Ω[C⁄A] where
  toFun := KaehlerDifferential.map A A B C
  map_add' := map_add (KaehlerDifferential.map A A B C)
  map_smul' b ω := by
    simpa only [algebraMap_smul] using (KaehlerDifferential.map A A B C).map_smul b ω

end CrystallinePDDeRham
