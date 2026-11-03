/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Localization.TensorProduct

/-!
# Universal injectivity of localization maps

This file relates universal injectivity of the action of every denominator to universal
injectivity of the canonical map into a localized module.
-/

@[expose] public section

universe u v w z

namespace LocalizedModule

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

end LocalizedModule
