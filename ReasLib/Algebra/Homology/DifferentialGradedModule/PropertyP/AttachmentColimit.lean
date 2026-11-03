/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.AttachmentTower

/-!
# Private proposal: the quotient colimit of the actual attachment tower

The carrier is the direct sum of stage carriers modulo the image of `id - shift`.
All descents specify their functions before the well-definedness laws.
-/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.PropertyP.PrivateConstruction
