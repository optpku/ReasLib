/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberSupportDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.RingTheory.Catenary.FiniteType
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Specialization of cycles over a discrete valuation ring

This file constructs the specialization map on cycles of a scheme locally of
finite type over a discrete valuation ring.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry

/-- A scheme locally of finite type over a discrete valuation ring is locally Noetherian. -/
theorem isLocallyNoetherian_of_locallyOfFiniteType_dvr
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

namespace Scheme.Hom

/-- Scheme-theoretic fibres of a locally finite type morphism are locally Noetherian. -/
instance instIsLocallyNoetherian_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) :
    IsLocallyNoetherian (f.fiber s) := by
  exact @LocallyOfFiniteType.isLocallyNoetherian
    (Limits.pullback f (S.fromSpecResidueField s)) (Spec (S.residueField s))
    (Limits.pullback.snd f (S.fromSpecResidueField s))
    (MorphismProperty.pullback_snd _ _ inferInstance)
    (isLocallyNoetherian_Spec.mpr inferInstance)

/-- The standard dimension function on a scheme-theoretic fibre, obtained by viewing the
fibre as a scheme locally of finite type over the residue field of the base point. -/
noncomputable abbrev fiberDimensionFunction {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    f.fiber s → ℤ :=
  @Scheme.Hom.relativeDimensionFunction _ _ (f.fiberToSpecResidueField s)
    (inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))) (fun _ ↦ 0)

/-- The fibre dimension function is the relative dimension function of
`fiberToSpecResidueField` against the zero function on the residue field. -/
theorem fiberDimensionFunction_apply {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S)
    (x : f.fiber s) :
    f.fiberDimensionFunction s x =
      @Scheme.Hom.relativeDimensionFunction _ _ (f.fiberToSpecResidueField s)
    (inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))) (fun _ ↦ 0) x := rfl

/-- The generic fibre `X_K` of a morphism to the spectrum of a domain. -/
noncomputable abbrev genericFiber {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  f.fiber (genericPoint (Spec (CommRingCat.of R)))

/-- The closed fibre `X_κ` of a morphism to the spectrum of a local ring. -/
noncomputable abbrev specialFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  f.fiber (IsLocalRing.closedPoint R)

/-- The canonical immersion of the generic fibre into `X`. -/
noncomputable abbrev genericFiberι {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    f.genericFiber ⟶ X :=
  f.fiberι (genericPoint (Spec (CommRingCat.of R)))

/-- The canonical immersion of the special fibre into `X`. -/
noncomputable abbrev specialFiberι {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiber ⟶ X :=
  f.fiberι (IsLocalRing.closedPoint R)

/-- The generic fibre is the fibre over the generic point. -/
theorem genericFiber_fiber {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    f.genericFiber = f.fiber (genericPoint (Spec (CommRingCat.of R))) := rfl

/-- The special fibre is the fibre over the closed point. -/
theorem specialFiber_fiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiber = f.fiber (IsLocalRing.closedPoint R) := rfl

/-- The scheme-theoretic image in `X` of the reduced closure of a point of the generic
fibre. -/
noncomputable def pointImage {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber) : X.IdealSheafData :=
  (PointClosure.ι z ≫ f.genericFiberι).ker

/-- The closed subscheme of the special fibre obtained by pulling back the scheme-theoretic
image of a generic-fibre point. -/
noncomputable def pointImageSpecial {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber) :
    f.specialFiber.IdealSheafData :=
  (f.pointImage z).comap f.specialFiberι

private theorem fiberι_quasiCompact_of_isAffine {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (s : S) : QuasiCompact (f.fiberι s) :=
  inferInstanceAs (QuasiCompact (Limits.pullback.fst f (S.fromSpecResidueField s)))

/-- The scheme-theoretic image of the reduced closure of a generic-fibre point is the
closure of its image in `X`. -/
theorem pointImage_spec {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber) :
    ((f.pointImage z).support : Set X) =
      closure (Set.range (PointClosure.ι z ≫ f.genericFiberι)) := by
  letI := fiberι_quasiCompact_of_isAffine f
    (genericPoint (Spec (CommRingCat.of R)))
  simpa only [pointImage] using
    (Scheme.Hom.support_ker (PointClosure.ι z ≫ f.genericFiberι))

/-- The support of the special-fibre pullback of a point image is the preimage of the
ambient scheme-theoretic image. -/
theorem support_pointImageSpecial {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : f.genericFiber) :
    ((f.pointImageSpecial z).support : Set (f.specialFiber)) =
      (f.pointImage z).support.preimage f.specialFiberι.continuous := by
  exact congrArg (fun Z : Closeds f.specialFiber ↦ (Z : Set f.specialFiber))
    (IdealSheafData.support_comap (f.pointImage z) f.specialFiberι)

private theorem genericFiber_mem_open_of_pointImageSpecial
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (z : f.genericFiber) (U : X.Opens) {x : f.specialFiber}
    (hx : x ∈ (f.pointImageSpecial z).support) (hU : f.specialFiberι x ∈ U) :
    f.genericFiberι z ∈ U := by
  have hx' : f.specialFiberι x ∈
      closure (Set.range (PointClosure.ι z ≫ f.genericFiberι)) := by
    change x ∈ ((f.pointImageSpecial z).support : Set f.specialFiber) at hx
    rw [support_pointImageSpecial] at hx
    change f.specialFiberι x ∈ ((f.pointImage z).support : Set X) at hx
    rwa [pointImage_spec] at hx
  obtain ⟨_, hyU, y, rfl⟩ := mem_closure_iff.mp hx' U U.isOpen hU
  have hy : PointClosure.ι z y ∈ closure ({z} : Set f.genericFiber) := by
    have hr : Set.range (PointClosure.ι z) = closure ({z} : Set f.genericFiber) :=
      IdealSheafData.range_vanishingIdeal_subschemeι (PointClosure.closedSubset z)
    rw [← hr]
    exact ⟨y, rfl⟩
  have hopen : IsOpen (f.genericFiberι ⁻¹' (U : Set X)) :=
    U.isOpen.preimage f.genericFiberι.continuous
  obtain ⟨w, hwU, hwz⟩ := mem_closure_iff.mp hy _ hopen hyU
  have hw : w = z := hwz
  rw [← hw]
  exact hwU

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]

end Scheme.Hom

end AlgebraicGeometry
