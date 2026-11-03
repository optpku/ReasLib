/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Amitsur.Acyclic
public import ReasLib.Algebra.Module.DescentDatum.Effectivity

/-!
# Reconstruction of a module from descent invariants

This file defines the degree-zero invariant submodule of a module descent datum
and its canonical scalar-extension map back to the underlying module.
-/

@[expose] public section

noncomputable section

open ModuleCat
open scoped TensorProduct TensorProduct.Right

namespace Module.DescentDatum

universe u

variable {R A N : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]

end Module.DescentDatum
