/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Residue fields of prime localizations

The residue field of the prime localization `Rₚ` is canonically the residue
field of `p`. This is the reusable ring-level comparison; chapter files can
add algebra or scalar-tower corollaries without rebuilding the equivalence.
@stack 0BRM
@stack 04GW
-/

universe u v

namespace Localization.AtPrime

/-- The maximal-ideal residue field of `Rₚ` is canonically the residue field
of `p`. -/
@[stacks 0BRM "residue field of a prime localization"]
noncomputable def residueFieldEquiv
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)).ResidueField ≃+*
      p.ResidueField := by
  change (IsLocalRing.maximalIdeal (Localization.AtPrime p)).ResidueField ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime p)
  exact (IsLocalRing.ResidueField.maximalIdealAlgEquiv
    (Localization.AtPrime p)).symm.toRingEquiv

/-- The canonical map from the residue field of `Rₚ` to any algebra over
`κ(p)`.  It is constructed solely from the canonical residue-field
identification, so it introduces no choice of a kernel proof or scalar tower. -/
@[stacks 04GW "canonical map from a prime-local residue field"]
noncomputable def residueMapOfAlgebra
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    {K : Type v} [CommRing K] [Algebra p.ResidueField K] :
    IsLocalRing.ResidueField (Localization.AtPrime p) →+* K :=
  (algebraMap p.ResidueField K).comp
    ((residueFieldEquiv p).toRingHom.comp
      (IsLocalRing.ResidueField.maximalIdealAlgEquiv
        (Localization.AtPrime p)).toRingHom)

end Localization.AtPrime
