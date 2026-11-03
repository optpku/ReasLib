/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.QuasiIso
public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyMaps
public import ReasLib.Algebra.Homology.HomologicalComplex.MonoEpi
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-base-good resolutions of differential graded modules

This file records the two existence interfaces used by downstream constructions: a fixed-base-good
cover that is epimorphic both degreewise and on cycles, and a fixed-base-good quasi-isomorphic
resolution.  These statements deliberately do not claim goodness after arbitrary base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}} 

namespace IsGoodAtBase

end IsGoodAtBase

end

end SheafOfModules.RingedSite.DifferentialGradedModule

end
