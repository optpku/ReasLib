/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.LeftTensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Multiplication
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection from tensor powers to symmetric powers

The canonical projection is defined degreewise by recursion: degree zero uses the symmetric unit,
and the successor step sends the leading tensor factor through the symmetric left-tensor map.
This is the topology-independent data owner for the symmetric quotient of the graded tensor
algebra.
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
