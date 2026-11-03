/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.LowerShriek
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction

/-! # Derived étale lower-shriek adjunction -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

namespace lowerShriekDerived

end lowerShriekDerived

namespace restrictFunctorDerived

end restrictFunctorDerived

end AlgebraicGeometry.AlgebraicSpace.Modules
