/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.TensorProduct.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed represented left factors in relative derived tensor towers

The stagewise relative derived tensor tower with an ordinary left-system representative is
functorial in the global right derived system.  Its explicit comparison to the ordinary tensor
source makes it another left-derived model of the existing fixed-left source; uniqueness of left
derived functors then identifies the two canonical tower constructions.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.TensorProduct.Derived.RepresentedLeft

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.TensorProduct.Derived.RepresentedLeft
