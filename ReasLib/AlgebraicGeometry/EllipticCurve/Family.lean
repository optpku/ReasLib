/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.RingTheory.PicardGroup.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField

/-!
# Scheme-theoretic elliptic curves

This file owns the geometric elliptic-curve package `(E, f, 0)` over a scheme, together
with morphisms of elliptic curves over a base map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.EllipticCurve

variable {S T : Scheme.{u}}

namespace IsEllipticCurve

end IsEllipticCurve

/-- The zero section of the base change `a* E`, obtained by lifting `(a ≫ 0, 𝟙 T)`. -/
def pullbackSection (E : Over S) (zero : S ⟶ E.left) (a : T ⟶ S)
    (hzero : zero ≫ E.hom = 𝟙 S) :
    T ⟶ pullback E.hom a :=
  pullback.lift (a ≫ zero) (𝟙 T)
    (((Category.assoc a zero E.hom).trans (congrArg (fun f => a ≫ f) hzero)).trans
      ((Category.comp_id a).trans (Category.id_comp a).symm))

/-- The lifted zero section projects to the identity on the test scheme. -/
theorem pullbackSection_snd (E : Over S) (zero : S ⟶ E.left) (a : T ⟶ S)
    (hzero : zero ≫ E.hom = 𝟙 S) :
    pullbackSection E zero a hzero ≫ pullback.snd E.hom a = 𝟙 T :=
  pullback.lift_snd _ _ _

/-- The lifted zero section composes with the projection to `E` as `a ≫ 0`. -/
theorem pullbackSection_fst (E : Over S) (zero : S ⟶ E.left) (a : T ⟶ S)
    (hzero : zero ≫ E.hom = 𝟙 S) :
    pullbackSection E zero a hzero ≫ pullback.fst E.hom a = a ≫ zero :=
  pullback.lift_fst _ _ _

variable {S' : Scheme.{u}}

/-- A morphism of elliptic curves over `a : S ⟶ S'` is a map on total spaces making a
cartesian square with `a` and sending the zero section of `E` to the zero section of `E'`. -/
structure HomOver (a : S ⟶ S') (E : Over S) (zero : S ⟶ E.left)
    (E' : Over S') (zero' : S' ⟶ E'.left) : Type u where
  /-- The underlying morphism of total spaces. -/
  hom : E.left ⟶ E'.left
  /-- The square formed with the structure morphisms and `a` is cartesian. -/
  isPullback : IsPullback hom E.hom E'.hom a
  /-- The morphism sends the zero section of `E` to the zero section of `E'`. -/
  comm_zero : zero ≫ hom = a ≫ zero'

namespace HomOver

/-- The identity morphism of an elliptic curve over itself. -/
def id (E : Over S) (zero : S ⟶ E.left) : HomOver (𝟙 S) E zero E zero where
  hom := 𝟙 E.left
  isPullback := IsPullback.id_horiz E.hom
  comm_zero := (Category.comp_id zero).trans (Category.id_comp zero).symm

end HomOver

end AlgebraicGeometry.EllipticCurve
