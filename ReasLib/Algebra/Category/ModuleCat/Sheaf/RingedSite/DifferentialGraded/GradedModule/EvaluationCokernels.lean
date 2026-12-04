/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.GradedModule.EvaluationKernels
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.ColimitWitness

/-!
# Imports for evaluating cokernels of graded modules

This module re-exports background for studying how evaluation at a fixed degree interacts with
cokernels of graded modules over a differential graded algebra on a ringed site. Its imports
provide access to graded-module limits and kernel preservation, exactness of tensor products,
and colimits of sheaves of modules.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
noncomputable section
universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra.GradedModule
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}} 

end SheafOfModules.RingedSite.DifferentialGradedAlgebra.GradedModule
