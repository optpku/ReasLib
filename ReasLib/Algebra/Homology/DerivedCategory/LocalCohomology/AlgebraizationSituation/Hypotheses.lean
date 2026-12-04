/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Stabilization
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion.Stabilization
public import ReasLib.RingTheory.Jacobson.Ideal

/-!
# Depth and Jacobson conditions for algebraization

This module reexports depth conditions along prime chains and on punctured spectra of adic
completions. It also exposes the imports for local cohomology stabilization and for describing
the Jacobson radical as the Jacobson ideal of the zero ideal.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

end Ideal.LocalCohomology.AlgebraizationSituation
