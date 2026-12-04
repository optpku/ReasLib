/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.GradedModuleCat.IdealPowerTorsion
public import ReasLib.RingTheory.AdicCompletion.GradedQuotient
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtension
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.ModuleSystem
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction

/-!
# Graded modules in formal algebraization

This module re-exports graded module categories and the quotient grading induced
by the powers of a homogeneous ideal. It brings these together with ideal-power
torsion, inverse systems of finite modules, and the canonical extension,
completion, and restriction of coherent formal modules.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup.Graded

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜]

end AlgebraicGeometry.AffineAlgebraizationSetup.Graded
