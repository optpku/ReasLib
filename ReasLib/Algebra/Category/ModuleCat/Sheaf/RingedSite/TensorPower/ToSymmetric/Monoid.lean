/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.ToSymmetric
import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded tensor-to-symmetric quotient morphism

The degreewise tensor-to-symmetric projections assemble into a morphism of Mathlib monoid objects
in naturally graded module sheaves. Naturality packages these quotient morphisms as a natural
transformation of graded algebra functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.TensorPower
