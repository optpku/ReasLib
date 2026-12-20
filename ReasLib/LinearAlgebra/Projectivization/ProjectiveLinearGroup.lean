/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# The projective general linear group

Over a division ring, the projective general linear group of a module
is the image of its general linear group in the permutation group of
its projective space. The canonical homomorphism sends each linear
automorphism to the permutation it induces on projective points.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

universe u v

/-- The projective general linear group is the effective image of the general linear group
acting on projective space. -/
abbrev ProjectiveGeneralLinearGroup
    (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] : Type _ :=
  ((MulAction.toPermHom (LinearMap.GeneralLinearGroup K V) (ℙ K V)).range :
    Subgroup (Equiv.Perm (ℙ K V)))

namespace ProjectiveGeneralLinearGroup

variable (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The canonical homomorphism from the general linear group to the effective projective
general linear group. -/
def mk : LinearMap.GeneralLinearGroup K V →* ProjectiveGeneralLinearGroup K V :=
  (MulAction.toPermHom (LinearMap.GeneralLinearGroup K V) (ℙ K V)).rangeRestrict

end ProjectiveGeneralLinearGroup

end Projectivization
