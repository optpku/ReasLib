/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.GradedModule.EvaluationCokernels
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Exactness for differential graded modules on ringed sites

This module re-exports graded module evaluation on ringed sites, along with Mathlib's
abelian category structure for homological complexes and lemmas on the homology sequences
associated to short exact sequences.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
noncomputable section
universe u v w

namespace SheafOfModules.RingedSite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}} 

namespace DifferentialGradedAlgebra.GradedModule

end DifferentialGradedAlgebra.GradedModule

namespace DifferentialGradedModule

end DifferentialGradedModule
end SheafOfModules.RingedSite
