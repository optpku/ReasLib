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

public import ReasLib.Algebra.CentralSimple.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.BrauerGroup.Defs

/-! # Scalar Extension of Central Simple Algebras

Scalar extension of a finite-dimensional central simple k-algebra along a field
extension k'/k yields a central simple k'-algebra.

## Main declarations

- `CSA.baseChange` — the scalar extension packaged as `CSA k'`

## References

- [Stacks Project, Tag 074H](https://stacks.math.columbia.edu/tag/074H)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace CSA

section

variable {k : Type u} [Field k]
variable (A : CSA.{u, w} k)
variable (k' : Type v) [Field k'] [Algebra k k']

/-- Scalar extension of a finite central simple `k`-algebra along a field extension,
packaged as `CSA k'`. -/
noncomputable def baseChange : CSA k' :=
  CSA.mk (AlgCat.of k' (k' ⊗[k] A))

end

end CSA

end
