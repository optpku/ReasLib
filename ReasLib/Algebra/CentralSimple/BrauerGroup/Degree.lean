/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/Basic.lean
  StacksCore/Algebra/Split/CentralSimple.lean
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import ReasLib.Algebra.CentralSimple.Splitting.Basic
import ReasLib.Tactic.StacksAttribute

/-! # Degree of a central simple algebra -/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- The matrix size determines the dimension over the ground field. -/
theorem IsSplit.finrank_eq (L : Type w) [Field L] [Algebra k L] {n : ℕ}
    (e : L ⊗[k] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) : Module.finrank k A = n * n := by
  rw [← Module.finrank_baseChange (R := L) (S := k) (M' := A), e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix]

namespace IsCentralSimple

variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]

/-- The degree of a central simple algebra `A` over `K`, i.e. the square root of its
dimension. By `isSquare_finrank`, the square root is exact. -/
noncomputable def degree : ℕ := Nat.sqrt (Module.finrank K A)

/-- The dimension of a central simple algebra is a perfect square. -/
@[stacks 074N]
theorem isSquare_finrank [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    IsSquare (Module.finrank K A) := by
  obtain ⟨n, _, ⟨e⟩⟩ : IsSplit K A (AlgebraicClosure K) := .of_isAlgClosed
  exact ⟨n, IsSplit.finrank_eq _ e⟩

theorem degree_sq_eq_finrank [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    degree K A ^ 2 = Module.finrank K A := by
  obtain ⟨n, hn⟩ := isSquare_finrank K A
  rw [degree, hn, ← pow_two, Nat.sqrt_eq']

theorem degree_pos [Nontrivial A] [Module.Finite K A] : 0 < degree K A :=
  Nat.sqrt_pos.mpr Module.finrank_pos

instance instNeZeroDegree [Nontrivial A] [Module.Finite K A] : NeZero (degree K A) :=
  ⟨(degree_pos K A).ne'⟩

end IsCentralSimple

/-- In every splitting the size of the matrix is the degree of the algebra. -/
@[stacks 0753 "the integer d is called the degree of A"]
theorem IsSplit.matrix_size_eq_degree (L : Type w) [Field L] [Algebra k L]
    {n : ℕ} (e : L ⊗[k] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    n = Algebra.IsCentralSimple.degree k A := by
  rw [Algebra.IsCentralSimple.degree, finrank_eq L e, ← pow_two, Nat.sqrt_eq']

end Algebra
