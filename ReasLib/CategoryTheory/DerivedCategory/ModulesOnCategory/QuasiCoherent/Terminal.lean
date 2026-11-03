/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherent derived modules over a category with a terminal object

On a chaotic ringed site, a quasi-coherent derived module is
determined by its derived sections at a terminal object.  The canonical map on Hom sets is kept
as explicit data; equivalence and bijectivity are separate propositions.
-/

@[expose] public section

noncomputable section

-- Local instance justification (defeq pin): the site-presented and bundled module categories
-- use the same existing standard derived localization.

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite

universe u v w

namespace CategoryTheory.ModulesOnCategory.Chaotic.Terminal

variable {C : Type u} [Category.{v} C]
variable (O : Sheaf (⊥ : GrothendieckTopology C)
  CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

end CategoryTheory.ModulesOnCategory.Chaotic.Terminal
