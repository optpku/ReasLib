/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.PropertyP
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Resolution

/-!
# Property P Resolutions of Differential Graded Bimodules
-/

@[expose] public section

universe u v w

namespace DifferentialGradedBimodule.PropertyP

variable {R : Type u} [CommRing R]

section EnvelopingCarrier

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

namespace Resolution

end Resolution

/- Lemma 22.28.4 (0FQK): every DG `(A, B)`-bimodule admits a property P resolution. -/

end EnvelopingCarrier

end DifferentialGradedBimodule.PropertyP
