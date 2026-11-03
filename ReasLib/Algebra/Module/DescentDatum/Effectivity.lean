/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.Canonical

/-!
# Effective module descent data

This file defines isomorphisms of concrete module descent data and the predicate
that a datum is induced, up to isomorphism, by scalar extension.
-/

@[expose] public section

noncomputable section

open ModuleCat
open scoped TensorProduct.Right

namespace Module.DescentDatum

universe u

variable {R A N N' : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

namespace Iso

end Iso

namespace IsEffective

end IsEffective

end Module.DescentDatum
