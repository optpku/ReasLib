/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.Algebra.Module.DifferentialOperator.Basic

/-!
# Module derivations

For a commutative ring `A`, an `A`-module `M`, and a derivation `θ : Derivation ℤ A A`,
`LinearMap.IsModuleDerivation D θ` expresses the Leibniz rule for a `ℤ`-linear
endomorphism `D` of `M`: applying `D` to `a • x` gives `a • D x + θ a • x`.
-/

@[expose] public section

universe u v

namespace LinearMap

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]

/-- A `ℤ`-linear endomorphism of an `A`-module is a module derivation along `θ` if it
satisfies the corresponding Leibniz rule for the `A`-action. -/
def IsModuleDerivation (D : Module.End ℤ M) (θ : Derivation ℤ A A) : Prop :=
  ∀ a x, D (a • x) = a • D x + θ a • x

namespace IsModuleDerivation

end IsModuleDerivation

end LinearMap
