/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Homology
import StacksCheckRecall

/-!
# Lemma 24.26.6

Cohomology descends through the DG derived localization.  ReasLib owns the descended functor,
its factorization through `Qh`, and the homological instance in every degree.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}} 

/- Lemma 24.26.6 (1) (0FT7): degree-zero cohomology is defined on the DG derived category. -/

/- Lemma 24.26.6 (2) (0FT7): derived cohomology recovers homotopy cohomology after `Qh`. -/

/- Lemma 24.26.6 (3) (0FT7): the descended cohomology functor is homological. -/

end SheafOfModules.RingedSite.DifferentialGradedModule
