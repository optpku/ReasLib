/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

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
