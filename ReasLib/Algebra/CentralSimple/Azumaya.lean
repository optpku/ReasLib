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
public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.LinearAlgebra.Basis.MulOpposite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Central Simple Algebras are Azumaya

Every finite-dimensional central simple k-algebra is Azumaya over k.

## Main declarations

- `CSA.instIsAzumaya` — the `IsAzumaya k A` instance for finite-dimensional central simple algebras

## References

- [Stacks Project, Tag 074I](https://stacks.math.columbia.edu/tag/074I)
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace CSA

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
variable [Algebra.IsCentral k A] [IsSimpleRing A]

/-- The left-right multiplication map of a finite-dimensional central simple algebra is bijective. -/
private theorem mulLeftRight_bijective :
    Function.Bijective (AlgHom.mulLeftRight k A) := by
  refine ⟨RingHom.injective _, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (AlgHom.mulLeftRight k A).toLinearMap) ?_ |>.mp (RingHom.injective _)⟩
  simp [Module.finrank_linearMap, MulOpposite.finrank]

/-- Every finite-dimensional central simple algebra is Azumaya over its field. -/
instance instIsAzumaya : IsAzumaya k A where
  bij := mulLeftRight_bijective

/-- The left-right multiplication map identifies `A ⊗[k] Aᵐᵒᵖ` with `Module.End k A`
for a finite-dimensional central simple algebra `A`. -/
noncomputable def mulLeftRightAlgEquiv (A : CSA.{u, v} k) :
    A ⊗[k] Aᵐᵒᵖ ≃ₐ[k] Module.End k A :=
  AlgEquiv.ofBijective (AlgHom.mulLeftRight k A)
    (IsAzumaya.AlgHom.mulLeftRight_bij (R := k) (A := A))

end CSA

end
