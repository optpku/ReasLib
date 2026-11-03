/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Basic

/-!
# Universal property of the DG derived category

This file specializes the localization universal property to the intrinsic homotopy category of
differential graded module sheaves.  The specialized lift, its factorization isomorphism, and
lifts of natural transformations avoid repeating the canonical functor `Qh` and the DG
quasi-isomorphism class at every use site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

-- Mathlib intentionally keeps this construction non-global because a global instance breaks
-- sheaf/free elaboration.  Localization lifts must reuse the intrinsic homotopy owner's choice.
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w x

namespace SheafOfModules.RingedSite.DifferentialGradedModule.DerivedCategory.Localization

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

variable {E : Type w} [Category.{x} E]

namespace facIso

end facIso

namespace liftNatTrans

end liftNatTrans

namespace liftNatIso

end liftNatIso

end

end SheafOfModules.RingedSite.DifferentialGradedModule.DerivedCategory.Localization
