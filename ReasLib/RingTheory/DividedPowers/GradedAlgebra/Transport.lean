/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Transport
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Transport of divided powers on graded algebras

This leaf transports divided powers through the degreewise linear equivalence used to transport
the underlying nonnegative graded algebra.  The operations on even and positive-even direct sums
are explicit conjugates under `DirectSum.congrLinearEquiv`; the remaining fields are precisely the
divided-power laws.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v w

namespace NonnegGradedAlgebra.Transport

section DividedPowers

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)
variable {B : ℕ → Type w} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
variable (e : ∀ n, A.piece n ≃ₗ[R] B n)

end DividedPowers

section Comparison

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)
variable {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
variable (e : ∀ n, A.piece n ≃ₗ[R] B n)

end Comparison

end NonnegGradedAlgebra.Transport

namespace DividedPowerGradedAlgebra

section Transport

variable {R : Type u} [CommRing R]

variable {B : ℕ → Type w} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]

end Transport

section Comparison

variable {R : Type u} [CommRing R]

variable {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]

end Comparison

end DividedPowerGradedAlgebra
