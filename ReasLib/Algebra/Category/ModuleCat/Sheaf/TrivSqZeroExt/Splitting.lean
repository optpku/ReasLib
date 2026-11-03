/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt

/-!
# Splitting a square-zero ring-sheaf surjection

A chosen section of a square-zero morphism of commutative ring sheaves identifies the source
with the trivial square-zero extension of the target by the kernel ideal, as sheaves of algebras.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite.TrivSqZeroExt

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TrivSqZeroExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O O' : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.TrivSqZeroExt

