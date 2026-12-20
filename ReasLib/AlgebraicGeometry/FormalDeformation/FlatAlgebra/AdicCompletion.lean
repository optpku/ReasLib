/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra

/-!
# Adic completion of ring deformations

Given a Noetherian `k`-algebra `P` and an ideal `J`, a deformation
`(A, Q) ⟶ (k, P)` completes to `(A, AdicCompletion J_Q Q) ⟶ (k, AdicCompletion J P)`.
-/

@[expose] public section

open CategoryTheory Functor
open scoped BasedFunctor

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatAlgebraCat

private theorem completion_factor_eval {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ r =>
    simpa using AdicCompletion.Ideal.mk_eq_mk I hmn r

end FlatAlgebraCat
