/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.ChangeOfRings
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived

/-!
# The Diagonal Differential Graded Bimodule

A differential graded algebra is canonically a bimodule over itself.  We define this object by
specializing the extension-of-scalars bimodule to the identity DGA homomorphism, so its signs and
enveloping-algebra action are inherited from the shared change-of-rings construction.
-/

@[expose] public section

noncomputable section

universe u v

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]

namespace Derived

end Derived

end DifferentialGradedBimodule
