/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The symmetric algebra as a total commutative monoid object

Unsigned braided totalization sends the ordinarily commutative graded symmetric algebra to a
commutative monoid object of module sheaves.  The construction is direct functor composition,
with a separate theorem exposing its underlying module functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.SymmetricAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.SymmetricAlgebra
