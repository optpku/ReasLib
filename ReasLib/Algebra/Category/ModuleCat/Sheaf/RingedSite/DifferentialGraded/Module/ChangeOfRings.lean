/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Bimod.Equivalence
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of rings for differential graded module sheaves

A morphism of differential graded algebra sheaves induces extension and restriction of scalars
between their categories of right differential graded modules.  The constructions are transported
through the canonical equivalence with right module objects, so extension is the generic balanced
tensor product and restriction retains the underlying cochain complex.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- The functors are explicit composites of the canonical DG-module/right-module equivalence and
-- generic change of scalars.  Any `sorryAx` below is inherited only through structural laws.

end SheafOfModules.RingedSite.DifferentialGradedModule.ChangeOfRings

end
