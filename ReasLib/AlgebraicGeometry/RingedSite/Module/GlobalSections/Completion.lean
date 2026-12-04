/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.OverBase
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.BaseIdeal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionMap
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.SpectralSequence.Cohomology
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation

/-!
# Global sections and derived completion

This module gathers the imports for studying global sections of sheaves of modules over a
sheaf of algebras, together with base ideals and derived completion on ringed sites. It
re-exports the cohomology spectral sequence for derived completion of modules and the
truncation spectral sequence for right-derived functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf.CommAlg
open FilteredComplex.Cohomology.Convergence
open FilteredComplex.RightDerived.SpectralSequence
open RingedSite.Hom.ModuleDerived
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.IdealSheaf
open DerivedCategory

noncomputable section

universe u

namespace SheafOfModules.CommAlg

variable {A : Type u} {C : Type u}
variable [CommRing A] [SmallCategory C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{u} A) CommRingCat.{u})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J (CommAlgCat.{u} A)}

end SheafOfModules.CommAlg
