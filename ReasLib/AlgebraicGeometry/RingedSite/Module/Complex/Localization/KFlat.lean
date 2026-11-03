/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes on localized ringed sites

This leaf owns the restriction theorem at the cochain-complex level.  The restriction functor and
its complex lift are imported from their lower-level owners, so users do not need to import a
chapter file to reuse K-flatness after localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.CochainComplex.IsKFlat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasBinaryProducts C]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [MonoidalCategory (ringedSiteModuleCategory J 𝒪)]
variable [MonoidalPreadditive (ringedSiteModuleCategory J 𝒪)]
variable (U : C)
variable [MonoidalCategory (SheafOfModules ((ringSheaf J 𝒪).over U))]
variable [MonoidalPreadditive (SheafOfModules ((ringSheaf J 𝒪).over U))]

end SheafOfModules.RingedSite.CochainComplex.IsKFlat
