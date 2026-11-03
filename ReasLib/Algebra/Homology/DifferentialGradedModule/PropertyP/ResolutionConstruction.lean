/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Resolution
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.AttachmentColimit

/-!
# Private proposal: a specified functorial property-P resolution

The constructor here is separate from the existing owner's Resolution file. It uses the
actual free-cell tower and the actual degreewise quotient, not `Resolution.nonempty`.
The remaining obligations are equations, exactness, admissibility, and the quasi-isomorphism
of this specified augmentation. No data is supplied by any of those propositions.
-/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.PropertyP.PrivateConstruction
