/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Algebra.FreeDimensional
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The subgroup fixing the distinguished unit

For a commutative ring `R` and nonzero dimension `d`, `AlgebraicGeometry.glFixOne R d`
is the stabilizer of the distinguished unit vector `FreeDimAlgebra.one R d` in the
general linear group of `Fin d → R`. The membership lemma characterizes this subgroup
by the condition that the linear automorphism sends the unit vector to itself.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry Matrix
noncomputable section
universe u

namespace AlgebraicGeometry

/-- The subgroup of general linear automorphisms fixing the distinguished unit. -/
def glFixOne (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    Subgroup (LinearMap.GeneralLinearGroup R (Fin d → R)) :=
  MulAction.stabilizer (LinearMap.GeneralLinearGroup R (Fin d → R)) (FreeDimAlgebra.one R d)

namespace GLFixOne

/-- Membership in the unit-fixing subgroup is the fixed-point condition. -/
theorem mem_iff {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (g : LinearMap.GeneralLinearGroup R (Fin d → R)) :
    g ∈ glFixOne R d ↔ g • FreeDimAlgebra.one R d = FreeDimAlgebra.one R d :=
  MulAction.mem_stabilizer_iff

end GLFixOne
end AlgebraicGeometry
