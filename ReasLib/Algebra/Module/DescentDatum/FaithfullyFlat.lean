/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.BaseChange

/-!
# Effective module descent along faithfully flat algebras

Module descent data along a faithfully flat algebra are effective, and their
canonical scalar-extension reconstruction maps are isomorphisms.
-/

@[expose] public section

noncomputable section

namespace Module.DescentDatum

universe u

variable {R A N : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [Module.FaithfullyFlat R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]

end Module.DescentDatum
