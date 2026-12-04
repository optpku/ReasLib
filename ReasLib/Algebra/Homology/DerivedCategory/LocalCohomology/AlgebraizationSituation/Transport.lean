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

/-!
# Localization and completion in algebraization

This module re-exports the depth conditions for algebraization, the extension of
ideals to prime localizations, and the corresponding quotients. It also exposes
the tensor-product description of adic completion for finite modules, the
Noetherianity of completions of Noetherian rings, and comparison with the quotient
by the defining ideal.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

end Ideal.LocalCohomology.AlgebraizationSituation
