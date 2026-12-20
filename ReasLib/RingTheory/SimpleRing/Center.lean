/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.SimpleRing.Field

/-!
# Centers of finite-dimensional simple algebras

Let `A` be a finite-dimensional algebra over a field `k` whose underlying ring is simple.
Its center is a field by simplicity and is finite-dimensional over `k` as a
subspace of `A`. The theorem `Subalgebra.center_finiteFieldExtension` packages these
two facts, showing that the center is a finite field extension of `k`.
-/

@[expose] public section

universe u v

namespace Subalgebra

/-- The center of a finite-dimensional simple algebra over a field is a finite field extension
of that field. -/
theorem center_finiteFieldExtension
    {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSimpleRing A] :
    FiniteDimensional k (center k A) ∧ IsField (center k A) := by
  exact ⟨inferInstance, IsSimpleRing.isField_center A⟩

end Subalgebra
