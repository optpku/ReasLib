/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.Smooth.Adic.Basic
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import Mathlib.RingTheory.AdicCompletion.Topology
public import ReasLib.RingTheory.RingHom.LiftingSquare
public import ReasLib.RingTheory.RingHom.SmallExtension
public import ReasLib.RingTheory.RingHom.SquareZero.Local
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.RingTheory.LocalRing.ResidueField.ClosedFiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import Mathlib.Algebra.Algebra.ZMod
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.BaseChange
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.JacobiZariski
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Smooth.Adic.PowerSeries
public import ReasLib.RingTheory.Smooth.Adic.RatFuncPowerSeries
import ReasLib.RingTheory.Henselian.StrictHenselian
import ReasLib.RingTheory.RingHom.Local.Integral
import ReasLib.RingTheory.Ideal.LocallyNilpotent
import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
public import ReasLib.FieldTheory.TensorProduct.Branch
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weakly unramified base change

This module owns the reusable base-change bridge behind Lemma 15.116.3.  The raw tensor product is
kept as the source field view, while `IsWeakSolutionFor` remains the canonical branchwise owner for
the normalized integral-closure map.

@stack 09ER
@stack 09EY
-/

open scoped TensorProduct
open IsExtensionOfDiscreteValuationRings
open DVR.Field

universe u v w x y z t

namespace DVR.BaseChange

section Tower

variable {A₁ : Type u} {B₁ : Type v} {C₁ : Type w}
variable [CommRing A₁] [CommRing B₁] [CommRing C₁]
variable [IsDomain A₁] [IsDiscreteValuationRing A₁]
variable [IsDomain B₁] [IsDiscreteValuationRing B₁]
variable [IsDomain C₁] [IsDiscreteValuationRing C₁]
variable [Algebra A₁ B₁] [Algebra B₁ C₁]
variable [IsExtensionOfDiscreteValuationRings A₁ B₁]
variable [IsExtensionOfDiscreteValuationRings B₁ C₁]

/-- A normalized three-ring tower whose two adjacent maps are weakly unramified.  The ring
carriers and their DVR structures are parameters of the tower; only the two ramification clauses
are bundled here, so the same object can be reused outside Kummer base change. -/
@[stacks 09EY "weakly unramified normalized tower"]
structure WeaklyUnramifiedTower (A₁ B₁ C₁ : Type*)
    [CommRing A₁] [CommRing B₁] [CommRing C₁]
    [IsDomain A₁] [IsDiscreteValuationRing A₁]
    [IsDomain B₁] [IsDiscreteValuationRing B₁]
    [IsDomain C₁] [IsDiscreteValuationRing C₁]
    [Algebra A₁ B₁] [Algebra B₁ C₁]
    [IsExtensionOfDiscreteValuationRings A₁ B₁]
    [IsExtensionOfDiscreteValuationRings B₁ C₁] : Prop where
  /-- Weak unramifiedness of the first normalized map. -/
  weak_left : WeaklyUnramified A₁ B₁
  /-- Weak unramifiedness of the second normalized map. -/
  weak_right : WeaklyUnramified B₁ C₁

namespace WeaklyUnramifiedTower

-- Proof strategy: return the `weak_left` field of `h`.

-- Proof strategy: return the `weak_right` field of `h`.

-- Proof strategy: pair `h.left` and `h.right`.

end WeaklyUnramifiedTower

end Tower

section SourceTower

variable {A : Type u} {B : Type v} {C : Type w}
variable {K : Type x} {L : Type y} {M : Type z} {K1 : Type t}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra A B] [Algebra B C]
variable [IsExtensionOfDiscreteValuationRings A B]
variable [IsExtensionOfDiscreteValuationRings B C]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field M] [Algebra B M] [Algebra C M] [Algebra K M] [Algebra L M]
variable [IsFractionRing C M] [IsScalarTower B C M] [IsScalarTower B L M]
variable [IsScalarTower K L M]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]
variable [FiniteDimensional K K1] [Algebra.IsSeparable K K1]

namespace SourceTower

-- Proof strategy: pair the structure fields `h.left_isField` and `h.right_isField`, then return
-- `h.normalized` with the domain, DVR, algebra, and extension arguments fixed by the displayed
-- fields of `h`.

-- Proof strategy: apply `FieldExtension.TensorProduct.composite_isField_iff.mpr` to
-- `h.right_isField`; the canonical equivalence identifies the iterated tensor product with
-- `M ⊗[K] K1`.

-- Proof strategy: project the left clause from `h.normalized`, keeping the explicit domain, DVR,
-- raw-algebra, and extension fields of `h` as the typeclass arguments.

-- Proof strategy: project the right clause from `h.normalized`, keeping the explicit domain, DVR,
-- tower-algebra, and extension fields of `h` as the typeclass arguments.

-- Proof strategy: use finite separability to identify the raw tensor field `M ⊗[K] K1` with
-- the reduced tensor product, and use its unique maximal branch to identify the chapter branch
-- localizations with the source and target integral closures in `h`; compose `h.left` and
-- `h.right` through ramification-index multiplicativity, then discharge
-- `IsWeakSolutionFor.iff_forall_ideals`.

end SourceTower

end SourceTower

section

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]

-- Proof strategy: use finiteness and separability to make the integral closure a Dedekind domain;
-- `DVR.Field.IsTotallyRamified.unique_branch` makes it local, and the Dedekind-local
-- characterization supplies its discrete valuation ring structure.

-- Proof strategy: decompose the finite separable tensor product into its field branches.  Total
-- ramification gives the unique branch and trivial residue extension over `A`, while weak
-- unramifiedness identifies the mapped maximal ideal over `B`; these facts force the product to
-- have one factor, hence the tensor product is a field.

-- Proof strategy: obtain `IsField (L ⊗[K] K1)` from
-- `tensorField_of_weaklyUnramified_of_totallyRamified`; finite separability makes the nilradical
-- quotient map an equivalence, so the reduced tensor product is the same field, and its integral
-- closure over the domain `B` is a domain.

-- Proof strategy: make the target integral closure Dedekind using finite separability and the
-- tensor-field result; transport the unique maximal branch and residue-field equality supplied by
-- total ramification across weakly unramified base change, then apply the local Dedekind-domain
-- characterization with the explicitly supplied domain witness `hB`.

-- Proof strategy: use the tensor-field theorem to show that the reduced tensor product has one
-- maximal branch; install the source and target DVR structures from the preceding normalization
-- theorems, identify the localized branch map with the canonical base-change map, and use
-- ramification-index preservation to prove its maximal-ideal equality via
-- `IsWeakSolutionFor.iff_map_maximalIdeal`.

end

end DVR.BaseChange

end
