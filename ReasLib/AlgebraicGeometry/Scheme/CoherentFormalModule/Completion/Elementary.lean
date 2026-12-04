/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Finite
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.IdealPowerTorsion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Inequalities

/-!
# Local conditions for coherent completion

This module re-exports local completion and depth infrastructure, including
the depth conditions along chains of primes used in algebraization. It also
collects uniform ideal-power torsion for coherent formal modules, where one
exponent annihilates all stages on all affine opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
