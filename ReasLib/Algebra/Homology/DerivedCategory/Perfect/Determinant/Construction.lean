/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.RingTheory.PicardGroup.Invertible
public import ReasLib.Algebra.Homology.CochainComplex.TwoTerm
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Two-term models for the determinant of a perfect complex

`CanonicalRingDeterminant.Model` records a cochain complex supported in degrees
`-1` and `0`, with finitely generated projective modules in both degrees.
`CanonicalRingDeterminant.refinementDifferential` adjoins a contractible summand
to such a complex by taking the direct sum of its differential with the identity
on the degree `-1` module of a second model.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CanonicalRingDeterminant

variable (R : Type u) [CommRing R]

/-- Finite-projective complexes in the actual two-term window. -/
structure Model where
  complex : CochainComplex (ModuleCat.{u} R) ℤ
  [ge : complex.IsStrictlyGE (-1)]
  [le : complex.IsStrictlyLE 0]
  [finiteNeg : Module.Finite R (complex.X (-1))]
  [projectiveNeg : Module.Projective R (complex.X (-1))]
  [finiteZero : Module.Finite R (complex.X 0)]
  [projectiveZero : Module.Projective R (complex.X 0)]

attribute [instance] Model.ge Model.le Model.finiteNeg Model.projectiveNeg
  Model.finiteZero Model.projectiveZero

/-- Add the contractible summand [Q⁻¹ --id--> Q⁻¹] to P. -/
def refinementDifferential (P Q : Model R) :
    ModuleCat.of R (P.complex.X (-1) × Q.complex.X (-1)) ⟶
      ModuleCat.of R (P.complex.X 0 × Q.complex.X (-1)) :=
  ModuleCat.ofHom (LinearMap.prodMap (P.complex.d (-1) 0).hom LinearMap.id)

end CanonicalRingDeterminant
