/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.HomOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived cross-index morphisms of ordinary left module systems

An ordinary left DG-module system has a canonical derived object at every stage.  A
cross-index morphism is a map from a later derived stage to the restriction of an earlier
derived stage along the corresponding opposite DGA transition.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived

variable {R : Type u} [CommRing R]

namespace HomOver

end HomOver

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived
