/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Bimod.Equivalence
public import ReasLib.Algebra.Homology.GradedObject.ZeroDifferential
public import ReasLib.CategoryTheory.Monoidal.Bimod.Free
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free differential graded modules

The free right module over a differential graded algebra is obtained by tensoring an underlying
cochain complex with the algebra.  For a graded sheaf of generators, the input complex is the
zero-differential complex on the degreewise free module sheaves.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {O : Sheaf J CommRingCat.{w}}

section GradedSheaf

variable [HasWeakSheafify J (Type w)]

end GradedSheaf

end SheafOfModules.RingedSite.DifferentialGradedModule

end
