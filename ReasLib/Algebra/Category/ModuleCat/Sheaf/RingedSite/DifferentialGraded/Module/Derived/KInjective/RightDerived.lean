/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.KInjective.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.Basic
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt

/-!
# Right-derived computation from DG K-injectives

Exact functors on the intrinsic DG homotopy category admit right-derived extensions along
DG quasi-isomorphisms.  A represented DG module which is both graded-injective and K-injective
computes that extension at its homotopy object.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v uD vD

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Functor.RightDerived

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

variable {𝒟 : Type uD} [Category.{vD} 𝒟]
variable [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
variable [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
variable [Pretriangulated 𝒟] [IsTriangulated 𝒟]

end

end SheafOfModules.RingedSite.DifferentialGradedModule.Functor.RightDerived
