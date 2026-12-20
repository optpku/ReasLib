/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/SimpleRing/Centralizer.lean
-/

module

public import ReasLib.Algebra.CentralSimple.Centralizer.Simplicity

/-! # The double centralizer theorem -/

@[expose] public section

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- The double centralizer theorem: in a finite-dimensional central simple algebra `A`, the
centralizer of the centralizer of a simple subalgebra `B` is `B` itself. -/
@[stacks 074T "third part"]
theorem Subalgebra.centralizer_centralizer [FiniteDimensional F A] (B : Subalgebra F A)
    [IsSimpleRing B] :
    Subalgebra.centralizer F (Subalgebra.centralizer F (B : Set A) : Set A) = B := by
  have := B.centralizer_isSimple
  have : Nontrivial (Subalgebra.centralizer F (B : Set A)) :=
    ⟨1, 0, fun h ↦ one_ne_zero (α := A) (congrArg Subtype.val h)⟩
  refine (Subalgebra.eq_of_le_of_finrank_eq (Subalgebra.le_centralizer_centralizer F) ?_).symm
  have h3 := B.finrank_centralizer_mul_finrank.trans
    (Subalgebra.centralizer F (B : Set A)).finrank_centralizer_mul_finrank.symm
  rw [mul_comm] at h3
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Module.finrank_pos.ne') h3
