/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness of module sheaves at points

The pointwise predicate in this file is ordinary module flatness of the module-valued stalk.
This is preferable to encoding stalkwise flatness indirectly as exactness after forgetting the
stalk module to an additive group.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})
variable (p : GrothendieckTopology.Point.{max u v} J)
variable (M : ringedSiteModuleCategory J 𝒪)

/-- A module sheaf is flat at `p` when its module-valued stalk is flat over the stalk ring. -/
@[stacks 05VB "pointwise flatness"]
abbrev IsFlatAt : Prop :=
  Module.Flat (p.stalkCommRing 𝒪) (p.moduleStalk 𝒪 M)

section ConservativeFamily

variable {I : Type w} (points : I → GrothendieckTopology.Point.{max u v} J)

end ConservativeFamily

end SheafOfModules.RingedSite
