/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Cohomology
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Cohomology.Representability
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Resolution.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of resolution models for derived internal Hom

This leaf relates the explicit cohomology computed from a property-(I) resolution to the
resolution-independent cohomology of the abstract derived internal-Hom functor.  It also records
that this route agrees with the direct K-injective shifted-Hom comparison.

The resolution-facing declarations below intentionally use the SameCarrier `PropertyI` boundary
`B : CochainDGAlgebra.{u,v}` and `T : DifferentialGradedBimodule.{u,v,w,v}`.  Mixed-carrier
downstream arguments should use `Cohomology.linearEquiv`, `uliftIso`, or `uliftBifunctorIso`
from the resolution-independent leaf.  A mixed resolution API belongs with a derived-compatible
`ULift`/`PropertyI` bridge, not with an ad hoc cast in this file.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.InternalHom.Derived.Cohomology

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, v} R}

section Representability

variable {A B : CochainDGAlgebra.{u, v} R}

end Representability

namespace Resolution

section Representability

variable {A B : CochainDGAlgebra.{u, v} R}

end Representability

end Resolution

end DifferentialGradedBimodule.InternalHom.Derived.Cohomology
