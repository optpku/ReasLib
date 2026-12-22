/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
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

/-!
# Grothendieck groups of vector bundles on schemes

This module defines the canonical comparison from the Grothendieck group of finite locally
free modules to the triangulated Grothendieck group of perfect derived modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The Grothendieck group of finite locally free `O_X`-modules, with relations from
ambient short exact sequences. -/
abbrev VectorBundleK0 (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.GrothendieckGroup
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)

namespace VectorBundleK0

end VectorBundleK0

end AlgebraicGeometry.Scheme
