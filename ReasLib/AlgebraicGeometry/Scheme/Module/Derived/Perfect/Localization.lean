/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
import ReasLib.CategoryTheory.ObjectProperty.Representatives
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
import Mathlib.AlgebraicGeometry.Noetherian
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
import Mathlib.Order.WithBotTop
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Comparison
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Preadditive
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift

/-!
# Quasi-isomorphisms of bounded finite locally free complexes

This module defines the full subcategory of the homotopy category of
$\mathcal O_X$-modules on bounded cochain complexes with finite locally free
terms. It equips this subcategory with the morphism property obtained by
restricting the ambient quasi-isomorphisms, giving the class of maps to
invert in a localization.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Localization
open CategoryTheory.ObjectProperty
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Bounded homotopy objects of `X.Modules` whose terms are finite locally free. This is
`Kᵇ(𝒜)` for the additive category `𝒜` of finite locally free `𝒪_X`-modules. -/
def boundedFiniteLocallyFreeHomotopy (X : Scheme.{u}) :
    ObjectProperty (HomotopyCategory X.Modules (up ℤ)) :=
  fun K ↦ SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree K.as

/-- The homotopy category `Kᵇ(𝒜)` of bounded complexes of finite locally free
`𝒪_X`-modules. -/
abbrev BoundedFiniteLocallyFreeHomotopy (X : Scheme.{u}) :=
  (boundedFiniteLocallyFreeHomotopy X).FullSubcategory

namespace BoundedFiniteLocallyFreeHomotopy

/-- Quasi-isomorphisms in `Kᵇ(𝒜)`, obtained by restricting homotopy-category
quasi-isomorphisms. -/
abbrev quasiIso (X : Scheme.{u}) :
    MorphismProperty (BoundedFiniteLocallyFreeHomotopy X) :=
  fullSubcategoryLocalizationSystem (boundedFiniteLocallyFreeHomotopy X)
    (HomotopyCategory.quasiIso X.Modules (up ℤ))

end BoundedFiniteLocallyFreeHomotopy

end AlgebraicGeometry.Scheme
