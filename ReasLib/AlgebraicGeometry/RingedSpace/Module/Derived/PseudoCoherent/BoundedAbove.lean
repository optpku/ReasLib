/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Bounded.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Local
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherence from local upper bounds

This leaf packages the two local bounded-above criteria for pseudo-coherence.  The hypotheses own
the API, so the complex or derived object and the coherence index are inferred downstream.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex.IsLocallyBoundedAbove

end CochainComplex.IsLocallyBoundedAbove

namespace ModuleDerived.IsLocallyBoundedAbove

end ModuleDerived.IsLocallyBoundedAbove

namespace ModuleDerived

end ModuleDerived

end AlgebraicGeometry.RingedSpace
