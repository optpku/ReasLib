/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberAssociatedCycle

/-!
# Specialization of cycles over a discrete valuation ring

The source-facing API uses the canonical scheme-theoretic images, specialization
coefficients and fibre associated cycles. Complete types are retained below.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry

#check (AlgebraicGeometry.isLocallyNoetherian_of_locallyOfFiniteType_dvr : ∀ {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f],
  IsLocallyNoetherian X)

namespace Scheme.Hom

#check (AlgebraicGeometry.Scheme.Hom.instIsLocallyNoetherian_fiber : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S),
  IsLocallyNoetherian (f.fiber s))

#check (AlgebraicGeometry.Scheme.Hom.fiberDimensionFunction : ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S),
  f.fiber s → ℤ)

#check (AlgebraicGeometry.Scheme.Hom.fiberDimensionFunction_apply : ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S)
    (x : f.fiber s),
  f.fiberDimensionFunction s x =
      @Scheme.Hom.relativeDimensionFunction _ _ (f.fiberToSpecResidueField s)
      (inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd f (S.fromSpecResidueField s)))) (fun _ ↦ 0) x)

#check (AlgebraicGeometry.Scheme.Hom.genericFiber : ∀ {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  Scheme.{u})

#check (AlgebraicGeometry.Scheme.Hom.specialFiber : ∀ {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  Scheme.{u})

#check (AlgebraicGeometry.Scheme.Hom.genericFiberι : ∀ {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  f.genericFiber ⟶ X)

#check (AlgebraicGeometry.Scheme.Hom.specialFiberι : ∀ {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  f.specialFiber ⟶ X)

#check (AlgebraicGeometry.Scheme.Hom.genericFiber_fiber : ∀ {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  f.genericFiber = f.fiber (genericPoint (Spec (CommRingCat.of R))))

#check (AlgebraicGeometry.Scheme.Hom.specialFiber_fiber : ∀ {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
  f.specialFiber = f.fiber (IsLocalRing.closedPoint R))

#check (AlgebraicGeometry.Scheme.Hom.pointImage : ∀ {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber),
  X.IdealSheafData)

#check (AlgebraicGeometry.Scheme.Hom.pointImageSpecial : ∀ {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber),
  f.specialFiber.IdealSheafData)

#check (AlgebraicGeometry.Scheme.Hom.pointImage_spec : ∀ {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber),
  ((f.pointImage z).support : Set X) =
      closure (Set.range (PointClosure.ι z ≫ f.genericFiberι)))

#check (AlgebraicGeometry.Scheme.Hom.support_pointImageSpecial : ∀ {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber),
  ((f.pointImageSpecial z).support : Set (f.specialFiber)) =
      (f.pointImage z).support.preimage f.specialFiberι.continuous)

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]

end Scheme.Hom

namespace Scheme.Modules

end Scheme.Modules

end AlgebraicGeometry
