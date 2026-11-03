/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closure of quasi-coherent derived modules on a chaotic site

The canonical section and restriction comparisons make `Chaotic.QC` a triangulated full
subcategory closed under arbitrary coproducts.  Mathlib's full-subcategory instances derive the
corresponding zero, shift, triangulated, and colimit structures from these two property owners.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open SheafOfModules.RingedSite

universe t u v w

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

end CategoryTheory.ModulesOnCategory.Chaotic
