/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Trivial square-zero extension sheaves on a ringed site

The sheaf of algebras `R ⊕ N` on a site, with objectwise `TrivSqZeroExt` rings.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TrivSqZeroExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The canonical right action of a commutative ring on one of its modules. -/
instance instModuleMulOpposite (R : CommRingCat.{w}) (M : ModuleCat.{w} R) :
    Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun x y ↦ mul_comm x y)

end SheafOfModules.RingedSite.TrivSqZeroExt
