/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reduction of p-adic integers modulo p

The reduction homomorphism gives `ZMod p` its algebra structure over `ℤ_[p]`.
The localization and deformation modules register this structure as an instance.
-/

@[expose] public section

noncomputable section

namespace PadicInt

/-- Reduction `ℤ_[p] → ZMod p` is the structure map of an algebra. -/
@[instance_reducible]
def instAlgebraZMod (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (ZMod p) :=
  PadicInt.toZMod.toAlgebra

attribute [local instance] instAlgebraZMod in
/-- The algebra map `ℤ_[p] → ZMod p` is `PadicInt.toZMod`. -/
theorem algebraMap_toZMod (p : ℕ) [Fact p.Prime] :
    algebraMap ℤ_[p] (ZMod p) = PadicInt.toZMod := rfl

end PadicInt
