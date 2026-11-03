/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Quotient
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# The kernel of a square-zero extension as a quotient module

For a square-zero morphism `π : A ⟶ Q`, the kernel ideal is annihilated by itself.  It therefore
descends canonically to a module over the quotient sheaf `A / ker π`.  This construction does not
choose a section of `π`; transporting it further to a `Q`-module belongs after the separate
first-isomorphism comparison `A / ker π ≅ Q`.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.KernelIdeal.IsSquareZero

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {A Q : Sheaf J CommRingCat.{w}} {π : A ⟶ Q}

section Sheafification

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end Sheafification

end SheafOfModules.RingedSite.KernelIdeal.IsSquareZero
