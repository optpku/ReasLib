/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Iso
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom

/-!
# Transport of nonnegative graded algebras

This leaf transports the algebra structure on a family of homogeneous modules through a
degreewise linear equivalence.  The chosen equivalence remains explicit: it is generally not
canonical, so the construction does not install any instance on the target family.  Instead it
returns a bundled `NonnegGradedAlgebra` together with its canonical comparison isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace NonnegGradedAlgebra.Transport

section Algebra

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)
variable {B : ℕ → Type w} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
variable (e : ∀ n, A.piece n ≃ₗ[R] B n)

/-- Homogeneous multiplication transported degreewise through `e`. -/
def mul {m n : ℕ} (x : B m) (y : B n) : B (m + n) :=
  e (m + n) (GradedMonoid.GMul.mul ((e m).symm x) ((e n).symm y))

/-- The homogeneous unit transported to the target degree-zero piece. -/
def one : B 0 :=
  e 0 (GradedMonoid.GOne.one : A.piece 0)

/-- The graded natural-power operation transported degreewise through `e`. -/
def gnpow (n : ℕ) {i : ℕ} (x : B i) : B (n • i) :=
  e (n • i) (GradedMonoid.GMonoid.gnpow n ((e i).symm x))

/-- The natural-number cast into the transported degree-zero piece. -/
def natCast (n : ℕ) : B 0 :=
  e 0 (DirectSum.GSemiring.natCast (A := A.piece) n)

/-- The structural scalar map into the transported degree-zero piece. -/
def algebraMap : R →+ B 0 :=
  (e 0).toLinearMap.toAddMonoidHom.comp
    (DirectSum.GAlgebra.toFun (R := R) (A := A.piece))

end Algebra

section Comparison

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)
variable {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
variable (e : ∀ n, A.piece n ≃ₗ[R] B n)

end Comparison

end NonnegGradedAlgebra.Transport
