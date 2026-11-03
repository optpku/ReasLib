/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The tensor algebra as a total monoid object

The graded tensor-power monoid is sent through the strong monoidal totalization functor.  This
retains the algebra structure on the coproduct of all tensor powers without duplicating either
the graded construction or Mathlib's transport of monoid objects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TensorAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

end SheafOfModules.RingedSite.TensorAlgebra
