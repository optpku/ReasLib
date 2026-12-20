/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import ReasLib.RingTheory.Etale.Neighborhood.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointed etale over-objects as neighborhoods

The category `CommAlgCat.Over.Etale.category R κ(p)` is a convenient
source-facing presentation.  The reusable geometric owner is
`PrimeSpectrum.EtaleNeighborhood p`; this leaf supplies the bridge between
the two presentations without introducing a second category or hiding the
selected point.  Ring-level localization data remains under
`PrimeSpectrum.EtaleNeighborhood`; the bundled `CommAlgCat` localization
object is placed here because it is the only part requiring a category.

@stack 04GV
-/

universe u v

namespace CommAlgCat.Over.Etale

/-- The point selected by an object over `κ(p)` is the kernel of its map to
the residue field. -/
@[stacks 04GV "selected point of a pointed etale algebra"]
noncomputable def selectedPoint
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) : PrimeSpectrum A.obj.left :=
  ⟨RingHom.ker A.obj.hom.hom.toRingHom, RingHom.ker_isPrime _⟩

end CommAlgCat.Over.Etale

namespace PrimeSpectrum.EtaleNeighborhood

/-- The localization of an etale neighborhood as a commutative algebra over
`Rₚ`.  This categorical wrapper uses the named, non-global ring-level
`U.localizationAlgebra`, so the scalar choice remains explicit at the
category boundary. -/
@[stacks 04GV "localized etale-neighborhood algebra object"]
noncomputable def localizationObject
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    CommAlgCat (Localization.AtPrime p.asIdeal) := by
  letI : Algebra (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime U.point.asIdeal) := U.localizationAlgebra
  exact CommAlgCat.of (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime U.point.asIdeal)

end PrimeSpectrum.EtaleNeighborhood
