/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact
public import ReasLib.Algebra.Module.FiniteLength.Determinant.ExteriorPower
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Restriction
public import ReasLib.RingTheory.Completion.CoefficientRing
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.RingHom.Local.Quotient

/-!
# Coefficient-field comparisons for finite-length determinants

This file constructs a common coefficient-field section for a finite family of
finite-length modules and compares the resulting determinant lines with top exterior powers.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace Module.FiniteLengthDeterminant.CoefficientField

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The module over a quotient ring induced by an ideal that annihilates the original
module. -/
def quotientModule (M : ModuleCat.{v} R) (I : Ideal R)
    (hAnn : Module.IsTorsionBySet R M I) : ModuleCat.{v} (R ⧸ I) :=
  @ModuleCat.of (R ⧸ I) inferInstance M inferInstance hAnn.module

/-- Restricting the quotient-module action along a chosen residue-field section gives a
bundled vector space over the residue field. -/
def coefficientModule (M : ModuleCat.{v} R) (I : Ideal R)
    (hAnn : Module.IsTorsionBySet R M I)
    (σ : IsLocalRing.ResidueField R →+* R ⧸ I) :
    ModuleCat.{v} (IsLocalRing.ResidueField R) :=
  (ModuleCat.restrictScalars σ).obj (quotientModule M I hAnn)

/-- The free-symbol map sends an admissible determinant family to its wedge under the
explicit coefficient-field action. -/
def comparisonFree (M : ModuleCat.{v} R) (hM : IsFiniteLength R M)
    (I : Ideal R) (hAnn : Module.IsTorsionBySet R M I)
    (σ : IsLocalRing.ResidueField R →+* R ⧸ I) :
    Free R M hM →ₗ[IsLocalRing.ResidueField R]
      ⋀[IsLocalRing.ResidueField R]^(length R M hM) (coefficientModule M I hAnn σ) :=
  Finsupp.linearCombination (IsLocalRing.ResidueField R) fun e : Symbol R M hM ↦
    exteriorPower.ιMulti (IsLocalRing.ResidueField R) (length R M hM) e.1

end Module.FiniteLengthDeterminant.CoefficientField
