/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.SimpleRing.Principal
public import ReasLib.Algebra.CentralSimple.Basic

/-! # Tensor Product of Central Simple Algebras

The tensor product of two finite-dimensional central simple k-algebras is again
a finite-dimensional central simple k-algebra.

## Main declarations

- `CSA.tensorProduct` — the tensor product packaged as `CSA k`

## References

- [Stacks Project, Tag 074G](https://stacks.math.columbia.edu/tag/074G)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace CSA

section

variable {k : Type u} [Field k]
variable (A : CSA.{u, v} k) (B : CSA.{u, w} k)

/-- The tensor product of finite central simple `k`-algebras, packaged as `CSA k`. -/
def tensorProduct : CSA.{u, max v w} k where
  toAlgCat := AlgCat.of k (A ⊗[k] B)

end

end CSA

end
