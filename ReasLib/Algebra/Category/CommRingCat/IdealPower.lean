/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
public import ReasLib.RingTheory.Ideal.Quotient.Pow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal-Power Quotient Systems

This file owns the sequential inverse system `A ⧸ I ^ n` of quotient rings and its positive
shift `A ⧸ I ^ (n + 1)`.  Both systems have canonical cones from `A`; the positive system also
has nilpotent successor kernels.
@stack 09AU
@stack 09AV
@stack 09AW
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.CommRingCat.IdealPower

variable {A : Type u} [CommRing A]

/-- Stage `n` of the ideal-power quotient system is `A ⧸ I ^ n`. -/
abbrev stage (I : Ideal A) (n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (A ⧸ I ^ n)

/-- The successor transition from `A ⧸ I ^ (n + 1)` to `A ⧸ I ^ n`. -/
abbrev step (I : Ideal A) (n : ℕ) : stage I (n + 1) ⟶ stage I n :=
  CommRingCat.ofHom (Ideal.Quotient.factorPowSucc I n)

/-- The sequential inverse system of all ideal-power quotients of `A`. -/
@[stacks 093M "ideal-power quotient ring inverse system"]
abbrev system (I : Ideal A) : SequentialInverseSystem CommRingCat.{u} :=
  Functor.ofOpSequence (step I)

/-- The quotient homomorphism from `A` to stage `n`. -/
abbrev projection (I : Ideal A) (n : ℕ) : CommRingCat.of A ⟶ stage I n :=
  CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))

namespace Positive

/-- Stage `n` of the positive ideal-power system is `A ⧸ I ^ (n + 1)`. -/
abbrev stage (I : Ideal A) (n : ℕ) : CommRingCat.{u} :=
  IdealPower.stage I (n + 1)

/-- The successor transition in the positive ideal-power system. -/
abbrev step (I : Ideal A) (n : ℕ) : stage I (n + 1) ⟶ stage I n :=
  IdealPower.step I (n + 1)

/-- The sequential inverse system of positive ideal-power quotients. -/
@[stacks 09AV "ideal-power quotient ring inverse system",
  stacks 09AW "ideal-power quotient ring inverse system",
  stacks 09AU "ideal-power quotient ring inverse system"]
abbrev system (I : Ideal A) : SequentialInverseSystem CommRingCat.{u} :=
  Functor.ofOpSequence (step I)

/-- The quotient homomorphism from `A` to positive stage `n`. -/
abbrev projection (I : Ideal A) (n : ℕ) : CommRingCat.of A ⟶ stage I n :=
  IdealPower.projection I (n + 1)

end Positive

end CategoryTheory.CommRingCat.IdealPower
