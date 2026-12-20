/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.GlobalSections

/-!
# Source ideals for maps of formal spectra

To compare quotient stages along a ring homomorphism `φ : A →+* B` between
admissible rings, a target ideal `J` requires a source ideal contained in
`φ⁻¹(J)`. This file defines that source ideal as the intersection of a chosen
ideal of definition of `A` with `φ⁻¹(J)` and proves the required containment.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace

namespace AlgebraicGeometry.FormalSpectrum

variable {A B : Type u} [CommRing A] [TopologicalSpace A]
  [TopologicalRing.IsAdmissibleRing A] [CommRing B] [TopologicalSpace B]
  [TopologicalRing.IsAdmissibleRing B]

/-- The source ideal used to compute the `J`-component of the induced section map: a fixed
ideal of definition of `A` intersected with the inverse image of `J`.  The resulting component
does not depend on this choice; see `sectionsMap_apply_of_le`. -/
def sourceIdeal (φ : A →+* B) (J : Ideal B) : Ideal A :=
  (TopologicalRing.IsPreadmissibleRing.exists_ideal_isIdealOfDefinition (R := A)).choose ⊓
    Ideal.comap φ J

/-- The source ideal is contained in the inverse image of the target ideal. -/
theorem sourceIdeal_le_comap (φ : A →+* B) (J : Ideal B) :
    sourceIdeal φ J ≤ Ideal.comap φ J :=
  inf_le_right

end AlgebraicGeometry.FormalSpectrum
