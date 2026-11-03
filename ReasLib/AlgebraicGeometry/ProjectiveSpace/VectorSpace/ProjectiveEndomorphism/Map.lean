/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- Projective classes of nonzero endomorphisms of `V`. -/
abbrev Space (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] :=
  Projectivization k (Module.End k V)

/-- The chosen nonzero representative of a projective endomorphism class. -/
abbrev representative (g : Space k V) : Module.End k V :=
  g.rep

/-- The projective class `[id_V]`. -/
def identity [Nontrivial V] : Space k V :=
  Projectivization.mk k (1 : Module.End k V) one_ne_zero

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism
