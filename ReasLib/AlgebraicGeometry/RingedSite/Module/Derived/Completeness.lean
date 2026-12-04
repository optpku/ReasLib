/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalizationAway
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition

/-!
# Derived completeness on a ringed site

This module gathers the imports for localization away from a section, ideal sheaves, and
sequential homotopy limits. It re-exports the passage from an ideal sheaf to the corresponding
ideal in each ring of sections, and the characterization of sequential homotopy limits by
Milnor triangles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules.RingedSite
open IdealSheaf

noncomputable section

universe u v w z

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived
