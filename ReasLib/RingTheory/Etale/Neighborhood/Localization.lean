/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.Etale.Neighborhood
public import ReasLib.RingTheory.Localization.AtPrime.ResidueField
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizations of etale neighborhoods

This leaf turns the bundled `PrimeSpectrum.EtaleNeighborhood` owner into the
prime-localization data used by henselization and stalk arguments.  The
relative localization algebra is deliberately named rather than registered
globally: Mathlib avoids a global `Algebra` instance here to prevent
localization diamonds.  The corresponding `CommAlgCat` object belongs to the
category bridge `CommAlgCat.Over.Etale.Neighborhood`, leaving this leaf at the
ring-theoretic layer.

@stack 04GV
-/

universe u v

namespace PrimeSpectrum.EtaleNeighborhood

/-- The canonical map from `Rₚ` to the localization of an etale neighborhood
at its selected point. -/
@[stacks 04GV "prime-localization map of an etale neighborhood"]
noncomputable abbrev localizationMap
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    Localization.AtPrime p.asIdeal →+*
      Localization.AtPrime U.point.asIdeal :=
  Localization.localRingHom p.asIdeal U.point.asIdeal
    (algebraMap R U.carrier) U.over

/-- The named `Rₚ`-algebra structure on `S_q` attached to an etale
neighborhood.  It is explicit because the corresponding Mathlib structure is
intentionally not a global instance. -/
@[stacks 04GV "relative prime-localization algebra of an etale neighborhood"]
noncomputable abbrev localizationAlgebra
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    Algebra (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime U.point.asIdeal) := by
  letI : U.point.asIdeal.LiesOver p.asIdeal := ⟨U.over⟩
  exact Localization.AtPrime.algebraOfLiesOver p.asIdeal U.point.asIdeal

/-- The residue-field equivalence induced by localizing an etale neighborhood
at its selected point. -/
@[stacks 04GV "residue-field equivalence after neighborhood localization"]
noncomputable def localizationResidueFieldEquiv
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).ResidueField ≃+*
      (IsLocalRing.maximalIdeal (Localization.AtPrime U.point.asIdeal)).ResidueField :=
  (Localization.AtPrime.residueFieldEquiv p.asIdeal).trans
    (U.residueFieldEquiv.trans
      (Localization.AtPrime.residueFieldEquiv U.point.asIdeal).symm)

end PrimeSpectrum.EtaleNeighborhood
