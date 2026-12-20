/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Etale.Neighborhood

@[expose] public section

/-!
# Residue-field projections of etale neighborhoods

An etale neighborhood already carries an equivalence from the base residue
field to the residue field at its selected point.  This leaf records its
inverse after the canonical map from the neighborhood algebra to that point's
residue field.  The result is an algebra homomorphism, rather than a global
algebra instance, so it can be used directly in tensor products and other
downstream constructions without creating competing scalar structures.
@stack 04GV
-/

universe u v

namespace PrimeSpectrum.EtaleNeighborhood

/-- The canonical map from an etale neighborhood algebra to the residue field
of its base point. -/
@[stacks 04GV "base residue-field projection of an etale neighborhood"]
noncomputable def toBaseResidueField {R : Type u} [CommRing R]
    {p : PrimeSpectrum R} (U : EtaleNeighborhood.{u, v} p) :
    U.carrier →ₐ[R] p.asIdeal.ResidueField :=
  U.residueFieldAlgEquiv.symm.toAlgHom.comp
    (IsScalarTower.toAlgHom R U.carrier U.point.asIdeal.ResidueField)

end PrimeSpectrum.EtaleNeighborhood
