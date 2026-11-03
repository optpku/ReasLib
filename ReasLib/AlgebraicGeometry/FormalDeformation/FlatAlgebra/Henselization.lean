/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.RingTheory.Henselian.Pair.Basic
public import ReasLib.RingTheory.Henselian.Pair.Category

/-!
# Henselization functor on ring deformation categories

A pair henselization `(P, J) ↦ (P^h, J^h)` induces a functor
`deformationCategory Λ k P ⥤ deformationCategory Λ k P^h` by sending a
deformation `(A, Q) ⟶ (k, P)` to `(A, Q^h) ⟶ (k, P^h)`.
-/

@[expose] public section

open CategoryTheory Functor RingPairCat

universe u

noncomputable section

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (P : Type u) [CommRing P] [Algebra k P]
variable (J : Ideal P)

end FlatAlgebraCat

end
