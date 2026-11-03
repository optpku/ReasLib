/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homology
import StacksCheckRecall

/-!
# Lemma 24.26.1

Degreewise cohomology on DG modules is inherited from the underlying cochain complex.  ReasLib
owns its factorization through the intrinsic DG homotopy category and its homological structure.
-/

@[expose] public section

open CategoryTheory ComplexShape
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

/- Lemma 24.26.1 (1) (0FT2): cohomology of the underlying cochain complex factors through
the intrinsic DG homotopy category. -/

/- Lemma 24.26.1 (2) (0FT2): degree-zero cohomology is homological. -/

end SheafOfModules.RingedSite.DifferentialGradedModule
