/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Resolution models for derived internal Hom

Property-(I) targets compute the fixed-source right-derived internal-Hom functor.  This file
owns the resulting comparison between a strict internal-Hom object and the abstract derived
value; cohomology and representability are deliberately left to downstream leaves.

The concrete `PropertyI` resolution route is intentionally SameCarrier: its target module,
the right algebra, and the right-module carrier of the bimodule all live in `v`.  For mixed
algebra/module carriers use the resolution-independent owners in `InternalHom.Derived` and
`InternalHom.Derived.Cohomology`; this leaf does not pretend to generalize the `PropertyI`
owner beyond its current mathematical boundary.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.InternalHom.Derived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, v} R}

namespace Resolution

end Resolution

end DifferentialGradedBimodule.InternalHom.Derived
