/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion

/-!
# Projective lines in projective vector spaces

A projective line in `ℙ(V)` is presented by a surjective linear map from `V` to a
two-dimensional vector space. This file constructs its projective-spectrum embedding and
records the basic properties of its underlying closed subset.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- A projective line in `ℙ(V)`, represented by a two-dimensional quotient of `V`. -/
structure Line (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] where
  /-- The quotient whose projectivization is the line. -/
  quotient : V →ₗ[k] (Fin 2 → k)
  /-- The quotient is onto the two-dimensional coordinate vector space. -/
  quotient_surjective : Function.Surjective quotient

namespace Line

/-- Construct a projective line from a surjective map to a two-dimensional coordinate vector
space. -/
def ofSurjective (q : V →ₗ[k] (Fin 2 → k)) (hq : Function.Surjective q) : Line k V where
  quotient := q
  quotient_surjective := hq

end Line

end AlgebraicGeometry.ProjectiveSpace.VectorSpace
