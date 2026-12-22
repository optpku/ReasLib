/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.CrossRefAttribute

/-!
# Orders of vanishing of meromorphic sections

This file records a local presentation of a meromorphic section at the generic point of a prime
divisor and computes its order of vanishing in the corresponding generic-point stalk.
-/

@[expose] public section

open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]

/-- Raw fraction data in the generic-point stalk of a prime divisor, together with the dimension
bound required to evaluate its order. -/
structure PrimeDivisorOrderPresentation
    (ℒ : X.Modules) (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (Z : PrimeDivisor X) where
  /-- The generic-point stalk has Krull dimension at most one. -/
  krullDimLE : Ring.KrullDimLE 1 Z.genericPointStalk
  /-- The quotient of the section by a chosen generator at the generic point. -/
  quotient : FractionRing Z.genericPointStalk

/-- Construct raw prime-divisor order data from a fraction in the generic-point stalk. -/
noncomputable def PrimeDivisorOrderPresentation.ofPrimeDivisor
    {ℒ : X.Modules} {s : X.toLocallyRingedSpace.meromorphicSections ℒ}
    (Z : PrimeDivisor X) (quotient : FractionRing Z.genericPointStalk) :
    PrimeDivisorOrderPresentation ℒ s Z where
  krullDimLE := by
    apply krullDimLE_of_coheight_le
    change Order.coheight ((irreducibleSetEquivPoints (α := X)) Z.support) ≤ 1
    rw [Order.coheight_orderIso, Z.coheight_eq_one]
  quotient := quotient

/-- The dimension bound and quotient stored by `ofPrimeDivisor` are the supplied canonical bound
and fraction. -/
theorem PrimeDivisorOrderPresentation.ofPrimeDivisor_spec
    {ℒ : X.Modules} {s : X.toLocallyRingedSpace.meromorphicSections ℒ}
    (Z : PrimeDivisor X) (quotient : FractionRing Z.genericPointStalk) :
    Ring.KrullDimLE 1 Z.genericPointStalk ∧
      (ofPrimeDivisor (ℒ := ℒ) (s := s) Z quotient).quotient = quotient := by
  exact ⟨(ofPrimeDivisor (ℒ := ℒ) (s := s) Z quotient).krullDimLE, rfl⟩

/-- The order attached to a quotient in the fraction field of a prime divisor's generic-point
stalk. -/
def primeDivisorOrderOfVanishingInGenericPointStalk
    (Z : PrimeDivisor X) (quotient : FractionRing Z.genericPointStalk)
    (krullDimLE : Ring.KrullDimLE 1 Z.genericPointStalk) : ℤ :=
  -- Local instance justification (defeq pin): `Ring.ordFrac` must use the
  -- caller-supplied `krullDimLE` dimension bound.
  letI := krullDimLE
  WithZero.log (Ring.ordFrac Z.genericPointStalk quotient)

/-- Unfolding form of `primeDivisorOrderOfVanishingInGenericPointStalk`. -/
theorem primeDivisorOrderOfVanishingInGenericPointStalk_def
    (Z : PrimeDivisor X) (quotient : FractionRing Z.genericPointStalk)
    (krullDimLE : Ring.KrullDimLE 1 Z.genericPointStalk) :
    primeDivisorOrderOfVanishingInGenericPointStalk Z quotient krullDimLE =
      -- Local instance justification (defeq pin): `Ring.ordFrac` must use the
      -- caller-supplied `krullDimLE` dimension bound.
      letI := krullDimLE
      WithZero.log (Ring.ordFrac Z.genericPointStalk quotient) := by
  rfl

/-- The order attached to raw prime-divisor fraction data. -/
def primeDivisorOrderOfVanishing
    {ℒ : X.Modules} (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (Z : PrimeDivisor X) (data : PrimeDivisorOrderPresentation ℒ s Z) : ℤ :=
  primeDivisorOrderOfVanishingInGenericPointStalk Z data.quotient data.krullDimLE

/-- Unfolding form of `primeDivisorOrderOfVanishing`. -/
theorem primeDivisorOrderOfVanishing_def
    {ℒ : X.Modules} {s : X.toLocallyRingedSpace.meromorphicSections ℒ}
    {Z : PrimeDivisor X}
    (data : PrimeDivisorOrderPresentation ℒ s Z) :
    primeDivisorOrderOfVanishing s Z data =
      primeDivisorOrderOfVanishingInGenericPointStalk Z data.quotient data.krullDimLE := by
  rfl

/-- A local presentation computes the order of vanishing through its quotient. -/
theorem PrimeDivisorOrderPresentation.orderOfVanishing_eq
    {ℒ : X.Modules} {s : X.toLocallyRingedSpace.meromorphicSections ℒ}
    {Z : PrimeDivisor X}
    (data : PrimeDivisorOrderPresentation ℒ s Z) :
    primeDivisorOrderOfVanishing s Z data =
      primeDivisorOrderOfVanishingInGenericPointStalk Z data.quotient data.krullDimLE :=
  primeDivisorOrderOfVanishing_def data

namespace RegularMeromorphicSectionOrderPresentation

end RegularMeromorphicSectionOrderPresentation

end AlgebraicGeometry.Scheme
