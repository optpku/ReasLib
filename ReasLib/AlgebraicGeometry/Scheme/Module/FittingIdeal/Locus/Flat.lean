/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Support
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.RingTheory.Flatness.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions

/-!
# The flat locus of a scheme module

The coproduct of the successive Fitting rank loci represents the locus where a finitely
presented module is flat.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The coproduct of all successive Fitting rank loci of a scheme module. -/
noncomputable abbrev fittingFlatLocus
    {S : Scheme.{u}} (F : S.Modules) : Scheme :=
  ∐ fun r : ℕ ↦ fittingRankLocus F r

/-- The canonical morphism from the coproduct of the Fitting rank loci to the ambient scheme. -/
noncomputable abbrev fittingFlatLocusι
    {S : Scheme.{u}} (F : S.Modules) : fittingFlatLocus F ⟶ S :=
  Sigma.desc fun r : ℕ ↦ fittingRankLocusι F r

end AlgebraicGeometry.Scheme
