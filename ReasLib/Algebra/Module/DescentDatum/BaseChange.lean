/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.Reconstruction

/-!
# Base change of effective module descent data

This file relates effectiveness of module descent data to faithfully flat base change.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Module.DescentDatum

universe u

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable [Module.FaithfullyFlat R A] [Module.FaithfullyFlat R R']

end Module.DescentDatum
