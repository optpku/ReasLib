/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Scalar matrices in the kernel of the projective quotient

Over a commutative ring, each unit gives an invertible scalar matrix. The map
`Matrix.ProjGenLinGroup.scalarToKer` sends a unit to that scalar matrix equipped
with the proof that its class in the projective general linear group is the
identity.
-/

@[expose] public section

universe u

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {R : Type u} [CommRing R]

/-- The scalar-matrix embedding of units into the kernel of `GL → PGL`. -/
def scalarToKer (d : ℕ) : Rˣ → (mk : GL (Fin d) R →* PGL(d, R)).ker :=
  fun unit ↦ ⟨GeneralLinearGroup.scalar (Fin d) unit, mk_scalar unit⟩

end Matrix.ProjGenLinGroup

end
