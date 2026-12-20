/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.DirectSum.GradedCommutative

/-!
# Bundled nonnegatively graded algebras

This file bundles a family of homogeneous pieces carrying Mathlib's external direct-sum algebra
classes. It also exposes the even, odd, and positive-even direct sums and the parity-sensitive
multiplication maps used by divided powers on graded algebras.
-/

@[expose] public section

open scoped DirectSum

universe u v

/-- A bundled nonnegatively graded algebra whose homogeneous pieces use Mathlib's
`DirectSum.GSemiring` and `DirectSum.GAlgebra` structures. -/
structure NonnegGradedAlgebra (R : Type u) [CommRing R] where
  /-- The homogeneous piece in each nonnegative degree. -/
  piece : ℕ → Type v
  /-- Additive group structure on the homogeneous pieces. -/
  [pieceAddCommGroup : ∀ n : ℕ, AddCommGroup (piece n)]
  /-- Scalar multiplication on the homogeneous pieces. -/
  [pieceModule : ∀ n : ℕ, Module R (piece n)]
  /-- Homogeneous multiplication and its graded semiring laws. -/
  [pieceGSemiring : DirectSum.GSemiring piece]
  /-- The graded algebra structure over `R`. -/
  [pieceGAlgebra : DirectSum.GAlgebra R piece]
  /-- Strict graded commutativity of homogeneous multiplication. -/
  [pieceIsStrictlyCommutative : DirectSum.Graded.IsStrictlyCommutative R piece]

attribute [instance] NonnegGradedAlgebra.pieceAddCommGroup
attribute [instance] NonnegGradedAlgebra.pieceModule
attribute [instance] NonnegGradedAlgebra.pieceGSemiring
attribute [instance] NonnegGradedAlgebra.pieceGAlgebra
attribute [instance] NonnegGradedAlgebra.pieceIsStrictlyCommutative

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)

/-- The unit in degree zero, selected from the bundled graded algebra. -/
abbrev one : A.piece 0 :=
  GradedMonoid.GOne.one

/-- Multiplication of homogeneous elements, selected from the bundled graded algebra. -/
abbrev mul {m n : ℕ} : A.piece m → A.piece n → A.piece (m + n) :=
  GradedMonoid.GMul.mul

/-- The family of even homogeneous pieces. -/
abbrev evenFamily : ℕ → Type v :=
  fun d ↦ A.piece (2 * d)

/-- The family of odd homogeneous pieces. -/
abbrev oddFamily : ℕ → Type v :=
  fun d ↦ A.piece (2 * d + 1)

/-- The direct sum of all even homogeneous pieces. -/
abbrev evenPart : Type v :=
  ⨁ d : ℕ, A.piece (2 * d)

/-- The direct sum of all odd homogeneous pieces. -/
abbrev oddPart : Type v :=
  ⨁ d : ℕ, A.piece (2 * d + 1)

/-- The direct sum of all positive even homogeneous pieces. -/
abbrev evenPositivePart : Type v :=
  ⨁ d : ℕ, A.piece (2 * (d + 1))

/-- The inherited additive structure on an even homogeneous piece. -/
instance evenFamilyAddCommMonoid (d : ℕ) : AddCommMonoid (A.evenFamily d) :=
  inferInstance

/-- The inherited module structure on an even homogeneous piece. -/
instance evenFamilyModule (d : ℕ) : Module R (A.evenFamily d) :=
  A.pieceModule (2 * d)

/-- The inherited additive structure on an odd homogeneous piece. -/
instance oddFamilyAddCommMonoid (d : ℕ) : AddCommMonoid (A.oddFamily d) :=
  inferInstance

/-- The inherited module structure on an odd homogeneous piece. -/
instance oddFamilyModule (d : ℕ) : Module R (A.oddFamily d) :=
  A.pieceModule (2 * d + 1)

/-- The additive structure on the even direct sum. -/
instance evenPartAddCommMonoid : AddCommMonoid A.evenPart :=
  DirectSum.instAddCommMonoid ℕ (fun d ↦ A.piece (2 * d))

/-- The module structure on the even direct sum. -/
instance evenPartModule : Module R A.evenPart :=
  DirectSum.instModule

/-- The additive structure on the odd direct sum. -/
instance oddPartAddCommMonoid : AddCommMonoid A.oddPart :=
  DirectSum.instAddCommMonoid ℕ (fun d ↦ A.piece (2 * d + 1))

/-- The module structure on the odd direct sum. -/
instance oddPartModule : Module R A.oddPart :=
  DirectSum.instModule

/-- The additive structure on the positive-even direct sum. -/
instance evenPositivePartAddCommMonoid : AddCommMonoid A.evenPositivePart :=
  DirectSum.instAddCommMonoid ℕ (fun d ↦ A.piece (2 * (d + 1)))

/-- The module structure on the positive-even direct sum. -/
instance evenPositivePartModule : Module R A.evenPositivePart :=
  DirectSum.instModule

/-- Reindexing a homogeneous piece along an equality of degrees. -/
def pieceCast {m n : ℕ} (h : m = n) : A.piece m →ₗ[R] A.piece n :=
  h ▸ LinearMap.id

/-- The homogeneous degree-`2 * d` inclusion into the even part. -/
abbrev evenHom (d : ℕ) : A.piece (2 * d) →ₗ[R] A.evenPart :=
  DirectSum.lof R ℕ (fun e ↦ A.piece (2 * e)) d

/-- The homogeneous degree-`2 * (d + 1)` inclusion into the positive-even part. -/
abbrev evenPositiveHom (d : ℕ) :
    A.piece (2 * (d + 1)) →ₗ[R] A.evenPositivePart :=
  DirectSum.lof R ℕ (fun e ↦ A.piece (2 * (e + 1))) d

/-- The canonical inclusion from the positive-even part into the even part. -/
def evenPositiveToEven : A.evenPositivePart →ₗ[R] A.evenPart :=
  DirectSum.toModule R ℕ A.evenPart fun d ↦ A.evenHom (d + 1)

/-- The submodule of the even part generated by all positive even pieces. -/
def evenPositiveSubmodule : Submodule R A.evenPart :=
  LinearMap.range A.evenPositiveToEven

/-- The homogeneous degree-`2 * d + 1` inclusion into the odd part. -/
abbrev oddHom (d : ℕ) : A.piece (2 * d + 1) →ₗ[R] A.oddPart :=
  DirectSum.lof R ℕ (fun e ↦ A.piece (2 * e + 1)) d

/-- The projection from the even part onto its positive-degree summands. -/
def evenToEvenPositive : A.evenPart →ₗ[R] A.evenPositivePart :=
  DirectSum.toModule R ℕ A.evenPositivePart fun
    | 0 => 0
    | d + 1 => A.evenPositiveHom d

/-- The unit of the even part, coming from homogeneous degree zero. -/
abbrev oneEven : A.evenPart :=
  A.evenHom 0 (GradedMonoid.GOne.one : A.piece 0)

end NonnegGradedAlgebra
