/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifts of graded modules over a differential graded algebra

This leaf constructs the grading shift in the tensor-morphism model of graded modules.  The
shift is independent of a differential: degree `n` after shifting by `k` is degree `n + k`
before shifting.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra.GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

namespace Shift

/-- Reassociation of the module-action target after a grading shift. -/
theorem actionIndex (n m k : ℤ) : (n + k) + m = (n + m) + k := by abel

end Shift

/-- Scoped notation for the grading shift of a graded module over a differential graded
algebra. -/
scoped[DifferentialGradedAlgebra.GradedModule] notation:max M:max "[" k:max "]" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra.GradedModule.Shift.obj M k

end SheafOfModules.RingedSite.DifferentialGradedAlgebra.GradedModule

end
