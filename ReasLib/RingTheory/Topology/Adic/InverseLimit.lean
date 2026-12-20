/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.RingTheory.Ideal.Filtration.AssociatedGraded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic topologies from sequential module inverse systems

For a sequential inverse system `F`, the filtration used in limit-topology arguments has
`F⁰ = ⊤` and `Fⁿ⁺¹ = ker(lim F ⟶ Fₙ)`. This indexing matches the standard associated-graded
argument and keeps the topology, filtration, and ideal compatibility as separate reusable layers.
-/

@[expose] public section

open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommRing A]

/-- The decreasing filtration on a sequential inverse limit with degree zero equal to the whole
limit and degree `n + 1` equal to the kernel of the projection to stage `n`. -/
@[stacks 0GYM "kernel filtration defining the limit topology"]
def limitFiltration (F : SequentialInverseSystem (ModuleCat.{v} A)) (n : ℕ) :
    Submodule A (limit F : ModuleCat.{v} A) :=
  match n with
  | 0 => ⊤
  | n + 1 => Functor.limitKernel F (Opposite.op n)

/-- An ideal is compatible with the limit filtration when multiplication raises filtration
degree by one. -/
@[stacks 0GYM "ideal compatibility of the inverse-limit filtration"]
def IsIdealCompatible
    (F : SequentialInverseSystem (ModuleCat.{v} A)) (I : Ideal A) : Prop :=
  ∀ n : ℕ, I • F.limitFiltration n ≤ F.limitFiltration (n + 1)

/-- Every transition presents stage `n` as the quotient of stage `n + 1` by
`I ^ (n + 1)`. -/
@[stacks 0GYM "successive ideal-power quotients in a module inverse system"]
def IsSuccessiveQuotient
    (F : SequentialInverseSystem (ModuleCat.{v} A)) (I : Ideal A) : Prop :=
  ∀ n : ℕ,
    LinearMap.ker (F.transitionMap (Nat.le_succ n)).hom =
        I ^ (n + 1) • (⊤ : Submodule A (F.obj (Opposite.op (n + 1)))) ∧
      Function.Surjective (F.transitionMap (Nat.le_succ n)).hom

namespace IsSuccessiveQuotient

variable {F : SequentialInverseSystem (ModuleCat.{v} A)} {I : Ideal A}

end IsSuccessiveQuotient

/-- A sequential inverse system has adic projection kernels from stage one when the kernel at
every positive stage `c` is `I ^ c` applied to the whole limit.  The name records that this is a
one-based projection statement, not the zero-based equation `limitFiltration n = I ^ n • ⊤`. -/
@[stacks 0EHA "ideal-power projection kernels on a sequential inverse limit"]
def HasAdicKernels
    (F : SequentialInverseSystem (ModuleCat.{v} A)) (I : Ideal A) : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    Functor.limitKernel F (Opposite.op c) =
      I ^ c • (⊤ : Submodule A (limit F : ModuleCat.{v} A))

namespace HasAdicKernels

variable {F : SequentialInverseSystem (ModuleCat.{v} A)} {I : Ideal A}

end HasAdicKernels

end CategoryTheory.SequentialInverseSystem
