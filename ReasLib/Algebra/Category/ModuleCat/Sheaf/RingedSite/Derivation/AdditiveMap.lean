/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation

/-!
# The additive morphism underlying a relative derivation

A relative derivation determines a natural morphism between the underlying additive sheaves.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u v w

namespace SheafOfModules.RelativeDerivation

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable {O₁ O₂ : Sheaf J CommRingCat.{w}}
variable {M : SheafOfModules (ringSheaf J O₂)}

end SheafOfModules.RelativeDerivation
