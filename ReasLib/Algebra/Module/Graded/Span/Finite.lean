/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite homogeneous generators of internally graded modules

This leaf owns finite-generation consequences of an internal decomposition of a module.  Unlike
the homogeneous-span construction, none of these statements needs a grading on the scalar ring or
a compatible graded scalar action: a homogeneous submodule is closed under the components supplied
by `DirectSum.Decomposition` already.
-/

@[expose] public section

noncomputable section

universe uι uA uM uσ

namespace Submodule.FG

variable {ι : Type uι} [DecidableEq ι]
variable {A : Type uA} [Semiring A]
variable {M : Type uM} [AddCommMonoid M] [Module A M]
variable {σ : Type uσ} [SetLike σ M] [AddSubmonoidClass σ M]

end Submodule.FG

namespace Module.Finite

variable {ι : Type uι} [DecidableEq ι]
variable {A : Type uA} [Semiring A]
variable {M : Type uM} [AddCommMonoid M] [Module A M]
variable {σ : Type uσ} [SetLike σ M] [AddSubmonoidClass σ M]

end Module.Finite

end
