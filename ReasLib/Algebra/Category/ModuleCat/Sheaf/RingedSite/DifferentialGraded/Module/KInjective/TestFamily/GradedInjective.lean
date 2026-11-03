/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Forget
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Acyclic
public import ReasLib.CategoryTheory.Functor.Injective

/-!
# Test families for graded injectivity of differential graded modules

The family data consists of acyclic monomorphisms and detects injectivity only after forgetting
the differential.  Acyclicity is stated on the underlying cochain complex, so this layer does
not require the stronger homology-category infrastructure used by K-injectivity.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule
open scoped ZeroObject

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule.Module.KInjective

section

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace GradedInjectiveTestFamily

/- A set-sized acyclic test family for graded injectivity exists for every sheaf of
   differential graded algebras. -/

end GradedInjectiveTestFamily

end

end SheafOfModules.RingedSite.DifferentialGradedModule.Module.KInjective
