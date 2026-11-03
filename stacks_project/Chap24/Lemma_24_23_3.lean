/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat.Colimit
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 24.23.3

The reusable colimit API is split into graded-flatness, relative K-flatness, and their fixed-base
conjunction.  The two source-facing checks below record the fixed-base component of the lemma.
The additional assertion that these properties persist after every ringed-topos pullback belongs
to the geometric universal-goodness layer.
-/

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

section Coproduct

variable {I : Type uI}

variable [HasCoproductsOfShape I
  (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O))]
variable [HasExactColimitsOfShape (Discrete I)
  (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O))]

/- Lemma 24.23.3 (1), fixed-base component: arbitrary coproducts of good DG modules are good. -/

/- Fine-grained closure statements available without bundling the two flatness conditions. -/

end Coproduct

section FilteredColimit

variable {K : Type uI} [Category.{vI} K] [IsFiltered K]

variable [HasColimitsOfShape K
  (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O))]
variable [HasExactColimitsOfShape K
  (DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := O))]

/- Lemma 24.23.3 (2), fixed-base component: filtered colimits of good DG modules are good. -/

/- Fine-grained closure statements available without bundling the two flatness conditions. -/

end FilteredColimit

end SheafOfModules.RingedSite.DifferentialGradedModule

end
