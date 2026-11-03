/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat.Admissible
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 24.23.2

Admissibility is defined in the category of differential graded modules and forgets only the
differential, retaining the graded action of the coefficient algebra.  The three atomic
two-out-of-three statements below are the fixed-base component of the source lemma.  Universal
base-change stability is deliberately kept in the geometric `RingedSite.ToposHom` layer.
-/

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable {O : Sheaf J CommRingCat.{max u v w}} 

/- Lemma 24.23.2 (1), fixed-base component: goodness passes to an admissible quotient. -/

/- Lemma 24.23.2 (2), fixed-base component: goodness is closed under admissible extensions. -/

/- Lemma 24.23.2 (3), fixed-base component: goodness passes to an admissible kernel. -/

/- The source-faithful admissibility predicate and its split-map characterization. -/

end SheafOfModules.RingedSite.DifferentialGradedModule

end
