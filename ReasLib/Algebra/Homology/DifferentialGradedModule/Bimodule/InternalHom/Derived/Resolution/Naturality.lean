/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Resolution
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of resolution models for derived internal Hom

The resolution-model comparison is contravariantly natural in the bimodule source and
covariantly natural in compatible maps of property-(I) resolutions.  The latter consumes a
`DifferentialGradedModule.PropertyI.Resolution.Map`, keeping the comparison square bundled at
the resolution layer rather than repeating a bare morphism and equation downstream.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.InternalHom.Derived.Resolution

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, v} R}

end DifferentialGradedBimodule.InternalHom.Derived.Resolution
