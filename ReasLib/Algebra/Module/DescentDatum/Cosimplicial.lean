/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.CosimplicialModule
public import ReasLib.Algebra.Module.DescentDatum

/-!
# Cosimplicial modules from module descent data

A module descent datum determines a module over the Amitsur cosimplicial ring.
Its degreewise modules are scalar extensions along the last vertex, and its
structure maps combine reindexing with the transition induced by descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory ModuleCat Opposite
open scoped ChangeOfRings TensorProduct

universe u

namespace Module.DescentDatum

variable {R A N N' : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

namespace Hom

end Hom

end Module.DescentDatum
