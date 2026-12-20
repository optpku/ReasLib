/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Algebra structures on successive ideal-power quotients

This leaf owns the canonical algebra and scalar-tower structures associated
to the quotient transition `R ⧸ I ^ (n + 1) → R ⧸ I ^ n`.
-/

@[expose] public section

universe u

namespace Ideal.Quotient

variable {R : Type u} [CommRing R]

/-- The canonical algebra structure on the quotient by `I ^ n` over the
quotient by `I ^ (n + 1)`, induced by `factorPowSucc`. -/
@[stacks 02HQ "successive ideal-power quotient algebra"]
instance powSuccAlgebra (I : Ideal R) (n : ℕ) :
    Algebra (R ⧸ I ^ (n + 1)) (R ⧸ I ^ n) :=
  RingHom.toAlgebra (factorPowSucc I n)

/-- The quotient maps `R → R ⧸ I ^ (n + 1) → R ⧸ I ^ n` form the canonical
scalar tower. -/
@[stacks 02HQ "successive ideal-power quotient scalar tower"]
instance powSuccIsScalarTower (I : Ideal R) (n : ℕ) :
    IsScalarTower R (R ⧸ I ^ (n + 1)) (R ⧸ I ^ n) :=
  IsScalarTower.of_algebraMap_eq
    (R := R) (S := R ⧸ I ^ (n + 1)) (A := R ⧸ I ^ n) fun _ ↦ rfl

/-- The algebra map of `powSuccAlgebra` is the quotient transition
`factorPowSucc`. -/
@[stacks 02HQ "successive ideal-power quotient algebra"]
theorem powSuccAlgebra_algebraMap (I : Ideal R) (n : ℕ) :
    algebraMap (R ⧸ I ^ (n + 1)) (R ⧸ I ^ n) = factorPowSucc I n :=
  rfl

namespace Power

end Power

end Ideal.Quotient
