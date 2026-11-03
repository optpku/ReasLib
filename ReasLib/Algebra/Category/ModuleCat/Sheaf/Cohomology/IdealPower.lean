/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.CategoryTheory.InverseSystem.Positive.Sequential
public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Multiplication
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical ideal-power actions on cohomology of module sheaves

The presented ideal-power terms and their multiplication diagrams live in the generic positive
inverse-system layer.  This leaf only identifies the associated-graded action on their exact-degree
site cohomology with the maps induced by those diagrams.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.PNatInverseSystem.IdealPower

noncomputable section

universe u v w

namespace CategoryTheory.SiteModuleCohomology.IdealPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]

section Cohomology

variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

end Cohomology

end CategoryTheory.SiteModuleCohomology.IdealPower
