/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReasLib.CategoryTheory.InverseSystem.Cone
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

/-!
# Sequential Inverse Systems of Commutative Rings

This file supplies ring-specific predicates for a sequential inverse system of commutative
rings.  The stages and transition maps remain those of
`CategoryTheory.SequentialInverseSystem`; only properties of their underlying ring homomorphisms
are added here.
@stack 0CQF
-/

@[expose] public section

open CategoryTheory Filter

universe u

namespace CategoryTheory.SequentialInverseSystem

/-- Every successor transition in a sequential inverse system of commutative rings is
surjective. -/
@[stacks 0CQF "surjective ring inverse system"]
def Surjective (F : SequentialInverseSystem CommRingCat.{u}) : Prop :=
  ∀ n : ℕ, Function.Surjective (F.stepMap n).hom

/-- Every successor transition in a sequential inverse system of commutative rings has locally
nilpotent kernel. -/
@[stacks 0CQF "locally nilpotent kernels in a ring inverse system"]
def KernelLocallyNilpotent (F : SequentialInverseSystem CommRingCat.{u}) : Prop :=
  ∀ n : ℕ, (RingHom.ker (F.stepMap n).hom).IsLocallyNilpotent

/-- From stage `n₀` onward, every successor transition in a sequential inverse system of
commutative rings has nilpotent kernel. -/
@[stacks 0CQF "nilpotent kernels from a stage onward"]
def KernelNilpotentFrom (F : SequentialInverseSystem CommRingCat.{u}) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → IsNilpotent (RingHom.ker (F.stepMap n).hom)

/-- A nilpotent tail for `P` consists of a stage satisfying `P` after which all successor
transition kernels are nilpotent. -/
@[stacks 0CQF "nilpotent tail of a stagewise property"]
def NilpotentTail
    (F : SequentialInverseSystem CommRingCat.{u}) (P : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, P n₀ ∧ F.KernelNilpotentFrom n₀

/-- A stagewise property either holds at every stage or has a nilpotent tail. -/
@[stacks 0CQF "all stages or a nilpotent tail"]
def AllOrTail
    (F : SequentialInverseSystem CommRingCat.{u}) (P : ℕ → Prop) : Prop :=
  (∀ n : ℕ, P n) ∨ F.NilpotentTail P

end CategoryTheory.SequentialInverseSystem

namespace CategoryTheory.Limits.Cone

end CategoryTheory.Limits.Cone
