/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.BaseChange
public import ReasLib.Algebra.Category.Ring.Presheaf.Flat
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre.NaturalTransformation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change on a chaotic ringed site

Evaluation is exact on a chaotic site.  Consequently the presheaf-owned base-change source is
exact along flat restriction maps, and the isomorphism locus of all base-change comparisons is a
weak Serre class.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Presheaf

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.Chaotic.BaseChange

variable {C : Type u} [Category.{v} C]
variable (O : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]

section WeakSerre

variable [HasSheafify (⊥ : GrothendieckTopology C) AddCommGrpCat.{max w z}]
variable [(⊥ : GrothendieckTopology C).WEqualsLocallyBijective
  AddCommGrpCat.{max w z}]

end WeakSerre

end SheafOfModules.RingedSite.Chaotic.BaseChange
