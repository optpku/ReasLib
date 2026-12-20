/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# External graded modules over internal graded algebras

An external graded module over the homogeneous pieces of an internally graded algebra carries a
canonical module structure over the ambient algebra. The construction first uses the direct-sum
graded action and then restricts scalars along the homogeneous decomposition equivalence.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

universe uι uκ uR uA uM

namespace DirectSum.Gmodule

variable {ι : Type uι} {κ : Type uκ}
variable {R : Type uR} {A : Type uA}
variable [DecidableEq ι] [AddMonoid ι]
variable [DecidableEq κ] [AddAction ι κ]
variable [CommSemiring R] [Semiring A] [Algebra R A]
variable (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
variable (M : κ → Type uM) [∀ j, AddCommMonoid (M j)]
variable [DirectSum.Gmodule (fun i ↦ 𝒜 i) M]

/-- The module over an internally graded algebra induced by an explicit graded action on its
homogeneous pieces. -/
@[reducible, stacks 052N "external graded module from an explicit graded action"]
def moduleFor (G : DirectSum.Gmodule (fun i ↦ 𝒜 i) M) : Module A (⨁ j, M j) :=
  @Module.compHom (⨁ i, 𝒜 i) A (⨁ j, M j) inferInstance inferInstance
    (@DirectSum.Gmodule.module ι κ (fun i ↦ 𝒜 i) M inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance G)
    inferInstance (DirectSum.decomposeRingEquiv 𝒜).toRingHom

/-- The module over an internally graded algebra induced by the external graded-module action on
its homogeneous pieces. -/
@[reducible, stacks 052N "external graded module over an internal graded algebra"]
def moduleOfDecomposition : Module A (⨁ j, M j) :=
  moduleFor 𝒜 M inferInstance

end DirectSum.Gmodule
