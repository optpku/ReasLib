/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Functorial
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.Graded
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.Topology.Sheaf.Pushforward
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.RingTheory.Depth
public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Sections near a closed subset of a punctured spectrum

For an ideal `I` of a Noetherian local ring `A`, this module considers open
neighborhoods of the intersection of `V(I)` with the punctured spectrum.
`neighborhoodSectionsModule` equips the sections of a sheaf of modules on
each such open with their natural `A`-module structure via the map to
`Spec A`. `neighborhoodSectionRestrict` gives the restriction function on
the underlying sections for an inclusion of neighborhoods.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

open Scheme Scheme.Modules
  RingedSpace.Module.Derived

/-- Sections on a neighborhood of the pullback of `V(I)`, regarded as an `A`-module
through the structural morphism from the punctured spectrum to `Spec(A)`. -/
@[expose] noncomputable def neighborhoodSectionsModule
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    ModuleCat.{u} A :=
  Scheme.Hom.sectionsModOverSpec (puncturedOpen A).ι V.unop.1 M

/-- Restriction of ordinary sections between neighborhoods, viewed on the carriers of
their canonical `A`-module structures. -/
@[expose] noncomputable def neighborhoodSectionRestrict
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) :
    neighborhoodSectionsModule A I M V → neighborhoodSectionsModule A I M W :=
  fun x ↦ (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
    ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map f x

end AlgebraicGeometry.PuncturedSpectrum
