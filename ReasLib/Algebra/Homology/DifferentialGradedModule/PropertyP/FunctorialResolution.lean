/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.ResolutionConstruction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective

/-!
# The specified property-P replacement and its homotopy descent

The strict all-labels replacement is deliberately not asserted additive: its value on a zero
map need not be zero. Naturality of its actual quasi-isomorphic augmentation and K-projectivity
of its source give representative independence and linearity after passing to homotopy classes.
-/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyP
variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, v} R)

namespace Resolution

end Resolution

end DifferentialGradedModule.PropertyP
