/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Equivalence
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Topology.Category.FinTopCat

/-!
# Separable-closure fibres of finite étale schemes

An algebraically closed extension of a field gives a geometric point of its spectrum.
For a finite étale scheme over the field, `finiteEtaleSepFiber` takes the fibre of the
small étale point defined by a chosen separable closure.

An embedding of that separable closure into an algebraically closed extension lands in
the subfield of elements separable over the base field. The resulting map is an
isomorphism onto this relative separable closure.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- An algebraically closed extension of a field determines a geometric point of its spectrum. -/
abbrev specFieldGeometricPoint (K Kbar : Type u)
    [Field K] [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar] :
    Scheme.GeometricPoint (Spec (.of K)) :=
  Scheme.GeometricPoint.of Kbar (Spec.map (CommRingCat.ofHom (algebraMap K Kbar)))

/-- The separable-closure-valued point fiber of a finite étale scheme over a field. -/
abbrev finiteEtaleSepFiber (K Ksep : Type u)
    [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (Y : Scheme.FiniteEtale (Spec (.of K))) : Type u :=
  (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
    (IsSepClosure.sep_closed K)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj
      ((Scheme.FiniteEtale.toEtale (Spec (.of K))).obj Y)

/-- The specified embedding lands in the relative separable closure inside `Kbar`. -/
def finiteEtaleSepFiber_separableInclusion (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosed Kbar] [IsSepClosure K Ksep] :
    Ksep →ₐ[K] separableClosure K Kbar :=
  (IsScalarTower.toAlgHom K Ksep Kbar).codRestrict (separableClosure K Kbar).toSubalgebra
    (fun x ↦ (Algebra.IsSeparable.isSeparable K x).map _
      (RingHom.injective (algebraMap Ksep Kbar)))

/-- The given separable closure is the relative separable closure inside `Kbar`. -/
def finiteEtaleSepFiber_separableEquiv (K Kbar Ksep : Type u)
    [Field K] [Field Kbar] [Field Ksep]
    [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
    [IsScalarTower K Ksep Kbar] [IsAlgClosed Kbar] [IsSepClosure K Ksep] :
    Ksep ≃ₐ[K] separableClosure K Kbar := by
  letI : IsSepClosed Ksep := IsSepClosure.sep_closed K
  exact AlgEquiv.ofBijective (finiteEtaleSepFiber_separableInclusion K Kbar Ksep)
    (Algebra.IsAlgebraic.algHom_bijective₂
      (finiteEtaleSepFiber_separableInclusion K Kbar Ksep)
      (IsSepClosed.lift : separableClosure K Kbar →ₐ[K] Ksep)).1

end AlgebraicGeometry.Scheme.Etale

end
