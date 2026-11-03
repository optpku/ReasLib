/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SectionAction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local-section action on sheaves of modules

This file is the sheaf-level bridge to the topology-independent presheaf owner
`PresheafOfModules.SectionAction.action`.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w})
variable (M : SheafOfModules.{z} (CategoryTheory.Sheaf.ringSheafOfComm O))

-- The morphism components come from the explicit presheaf-level `LinearMap.lsmul` owner.
-- Any `sorryAx` is confined to naturality and ring-homomorphism law fields.

end SheafOfModules
