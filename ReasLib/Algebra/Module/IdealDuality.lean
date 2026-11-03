/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

universe u v w

namespace Module.IdealDuality

variable (R : Type u) (E : Type v) [CommRing R]
  [AddCommGroup E] [Module R E]

/-- Restriction of an `E`-valued linear form to the submodule annihilated by an ideal. -/
def restrictToTorsion (I : Ideal R) (M : Type w) [AddCommGroup M] [Module R M] :
    (M →ₗ[R] E) →ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E) :=
  LinearMap.domRestrict' (Submodule.torsionBySet R M I)

end Module.IdealDuality
