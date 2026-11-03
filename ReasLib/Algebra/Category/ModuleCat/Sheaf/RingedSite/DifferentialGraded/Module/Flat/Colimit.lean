/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.Bimod.Flat.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of flat differential graded modules

This file specializes the generic cochain-monoid bimodule API to right DG modules on a ringed
site.  The coefficient, indexing-object, and indexing-morphism universes are independent.  The
extra shaped-colimit hypotheses are therefore explicit instead of silently restricting diagrams
to the default universe of the DG-module category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w uI vI

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {O : Sheaf J CommRingCat.{w}} 

namespace IsGradedFlat

end IsGradedFlat

namespace IsKFlat

end IsKFlat

namespace IsGoodAtBase

end IsGoodAtBase

end SheafOfModules.RingedSite.DifferentialGradedModule

end
