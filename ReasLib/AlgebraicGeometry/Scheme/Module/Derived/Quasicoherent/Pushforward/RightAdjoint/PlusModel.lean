/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.BaseChange.Isomorphism
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import Mathlib.Order.WithBotTop
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.RingTheory.PicardGroup.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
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
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Generation
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.KFlatModel
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dualizable

/-!
# Detecting functor isomorphisms in the bounded-below category

For two functors between bounded-below derived categories with quasi-coherent
cohomology, `Plus.isoOfAmbientIso` lifts a natural isomorphism between their
composites with the inclusion into the ambient unbounded derived category.
The construction uses full faithfulness of that inclusion.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace OpenImmersion

end OpenImmersion

/-- Lift an isomorphism detected after forgetting bounded-below quasicoherent objects to
the bounded-below category. -/
noncomputable def Plus.isoOfAmbientIso {X Y : Scheme.{u}}
    (F G : Plus X ⥤ Plus Y)
    (e : F ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ≅
        G ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)) : F ≅ G :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight
        (Plus X)).preimageIso e

end AlgebraicGeometry.Scheme.DerivedQCoh
