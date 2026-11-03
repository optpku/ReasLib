/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.AdicCompletion.FiniteModule
public import ReasLib.RingTheory.AdicCompletion.Noetherian

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

end Ideal.LocalCohomology.AlgebraizationSituation
