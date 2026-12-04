/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.KTheory.Milnor.Basic
public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant
public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization
public import ReasLib.RingTheory.Excellent
public import ReasLib.RingTheory.Localization.FractionRing.IntegralClosure
public import ReasLib.RingTheory.Localization.FractionRing.IntegralClosure.AtPrime
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Residue-field data for Milnor K-theory

Relative to a uniformizer of a discrete valuation ring, a nonzero fraction-field element
can be written as an integral power of the uniformizer times a unit of the ring. This
module chooses such a decomposition and reduces the unit factor to the residue field.

For a local domain, the branches of its normalization are the maximal ideals of the
integral closure in the fraction field lying over the closed point. The module provides
the residue-field map and degree for each branch, together with the graded Milnor K-groups
of the branch residue field and the base residue field.
-/

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors

universe u v w

namespace MilnorK

/-- A selected uniformizer used to present the explicit DVR symbol formula. -/
noncomputable def dvrUniformizer (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] : A :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible A)

/-- The exponent and unit in the normal form of a fraction-field unit relative to a specified
uniformizer. -/
noncomputable def dvrNormalFormWith
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (π : A) (hπ : Irreducible π) (x : Fˣ) : ℤ × Aˣ :=
  let h := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    hπ (Units.ne_zero x)
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

/-- The exponent and unit in the normal form relative to the selected DVR uniformizer. -/
noncomputable def dvrNormalForm
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] (x : Fˣ) : ℤ × Aˣ :=
  dvrNormalFormWith A F (dvrUniformizer A)
    (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible A)) x

/-- The residue of the unit part of the selected DVR normal form. -/
noncomputable def dvrResidueUnit
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] (x : Fˣ) :
    (IsLocalRing.ResidueField A)ˣ :=
  Units.map (IsLocalRing.residue A).toMonoidHom (dvrNormalForm A F x).2

/-- The residue of the unit part of the normal form relative to a specified uniformizer. -/
noncomputable def dvrResidueUnitWith
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (π : A) (hπ : Irreducible π) (x : Fˣ) :
    (IsLocalRing.ResidueField A)ˣ :=
  Units.map (IsLocalRing.residue A).toMonoidHom (dvrNormalFormWith A F π hπ x).2

/-- Maximal ideals of the normalization lying over the closed point of a local ring. -/
abbrev NormalizationBranch
    (A : Type u) (F : Type v) [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] :=
  {q : MaximalSpectrum (integralClosure A F) //
    q.asIdeal.LiesOver (IsLocalRing.maximalIdeal A)}

/-- The residue field attached to a branch of the normalization. -/
abbrev NormalizationBranch.ResidueField
    {A : Type u} {F : Type v} [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (b : NormalizationBranch A F) :=
  b.1.asIdeal.ResidueField

/-- The degree-`i` Milnor group of a normalization branch residue field. -/
abbrev NormalizationBranch.Group
    {A : Type u} {F : Type v} [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (i : ℕ) (b : NormalizationBranch A F) :=
  MilnorK.Group i b.ResidueField

/-- The degree-`i` Milnor group of the residue field of the local base. -/
abbrev LocalResidueGroup (A : Type u) [CommRing A] [IsLocalRing A] (i : ℕ) :=
  MilnorK.Group i (IsLocalRing.ResidueField A)

/-- The fraction field `F` is canonically an algebra over the localization at a normalization
branch. -/
@[implicit_reducible]
noncomputable def normalizationBranchAlgebra
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] (b : NormalizationBranch A F) :
    Algebra (Localization.AtPrime b.1.asIdeal) F :=
  IsLocalization.localizationAlgebraOfSubmonoidLe
    (Localization.AtPrime b.1.asIdeal) F b.1.asIdeal.primeCompl
      (nonZeroDivisors (integralClosure A F))
    b.1.asIdeal.primeCompl_le_nonZeroDivisors

/-- The localization at a normalization branch is an algebra in the given fraction field. -/
instance instAlgebraNormalizationBranch
    (A : Type u) (F : Type v) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (b : NormalizationBranch A F) :
    Algebra (Localization.AtPrime b.1.asIdeal) F :=
  normalizationBranchAlgebra A F b

namespace GradedTransfer

end GradedTransfer

/-- A normalization branch lies over the closed point of the local base. -/
instance instLiesOverNormalizationBranch
    {A : Type u} {F : Type v} [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (b : NormalizationBranch A F) :
    b.1.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) :=
  b.2

/-- The residue-field algebra of a normalization branch along the closed point. -/
instance instAlgebraResidueNormalizationBranch
    {A : Type u} {F : Type v} [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (b : NormalizationBranch A F) :
    Algebra (IsLocalRing.maximalIdeal A).ResidueField b.ResidueField :=
  Ideal.ResidueField.algebraOfLiesOver (IsLocalRing.maximalIdeal A) b.1.asIdeal

/-- The canonical residue-field map from the closed point of a local ring to a branch of its
normalization. -/
noncomputable def normalizationResidueMap
    (A : Type u) (F : Type v) [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (b : NormalizationBranch A F) :
    IsLocalRing.ResidueField A →+* b.ResidueField :=
  (algebraMap (IsLocalRing.maximalIdeal A).ResidueField b.ResidueField).comp
    (IsLocalRing.ResidueField.maximalIdealAlgEquiv A).toRingHom

/-- The finite degree of the residue-field extension attached to a normalization branch. -/
noncomputable def normalizationResidueDegree
    (A : Type u) (F : Type v) [CommRing A] [IsLocalRing A]
    [Field F] [Algebra A F] (b : NormalizationBranch A F) : ℕ :=
  Module.finrank (IsLocalRing.maximalIdeal A).ResidueField b.ResidueField

namespace NormalizationResidueTransfer

end NormalizationResidueTransfer

end MilnorK
