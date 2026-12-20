/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Bidiagonalization.Direct

/-!
# Bidiagonalization: Framework Entry

This file assembles oracle-routed unitary bidiagonalization through the
project's rectangular descent framework.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {𝕜 : Type v} [RCLike 𝕜]

/-- A rectangular matrix admits a unitary upper bidiagonalization if it lies outside
the image of the positive rectangular subtype or its smaller dimension is at most zero. -/
theorem bidiagonalization_base_univ (x : RectUniverse 𝕜) :
    ((∀ (x_sub : PosRectUniverse 𝕜), (x_sub : RectUniverse 𝕜) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      Bidiagonalization_P 𝕜 x := by
  intro hx
  rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
  · exact @base_bidiagonalization_empty_rows _ _ _ _ _ _ _ _ _ _
      (Fintype.card_eq_zero_iff.mp hrow) x.A
  · exact @base_bidiagonalization_empty_cols _ _ _ _ _ _ _ _ _ _
      (Fintype.card_eq_zero_iff.mp hcol) x.A

/-- If a rectangular matrix lies outside the image of the positive rectangular subtype or
its smaller dimension is at most zero, then either its column type is empty or it admits
a unitary upper bidiagonalization whose right factor fixes the least column coordinate. -/
theorem bidiagonalization_fixedRightHead_base_univ (x : RectUniverse 𝕜) :
    ((∀ (x_sub : PosRectUniverse 𝕜), (x_sub : RectUniverse 𝕜) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      BidiagonalizationFixedRightHead_P 𝕜 x := by
  intro hx
  rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
  · by_cases hn : Nonempty x.κ
    · exact Or.inl ⟨hn, by
        rw [@bidiagonal_matrix_eq_zero_of_isEmpty_rows _ _ _ _ _ _
          (Fintype.card_eq_zero_iff.mp hrow) x.A]
        exact hasUnitaryBidiagonalizationFixedRightHead_zero⟩
    · exact Or.inr (not_nonempty_iff.mp hn)
  · exact Or.inr (Fintype.card_eq_zero_iff.mp hcol)

/-- The rectangular strategy for unitary upper bidiagonalization, pairing the core
determined by the step oracle with its transport and lower-right block lifting laws. -/
noncomputable def bidiagonalization_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n)
    (hooks : BidiagonalizationDescentHooks oracle) :
    RectStrategyData 𝕜 (Bidiagonalization_P 𝕜) :=
  mkRectStrategyData
    (bidiagonalization_strategy_core 𝕜 oracle)
    (bidiagonalization_strategy_proof oracle hooks)

/-- The rectangular induction driver for unitary upper bidiagonalization, combining
the empty-axis base case with the strategy and descent laws for the given step oracle. -/
noncomputable def bidiagonalization_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n)
    (hooks : BidiagonalizationDescentHooks oracle) :
    RectSubtypeInductionInstance 𝕜 :=
  mkRectSubtypeInductionInstanceFromStrategy
    (Bidiagonalization_P 𝕜)
    bidiagonalization_base_univ
    (bidiagonalization_strategy_data oracle hooks)

/-- The rectangular strategy with the fixed-right-head target, pairing the boundary
oracle's core with its transport and lower-right block lifting laws. The target
allows empty columns and otherwise requires the right factor to fix the least column
coordinate. -/
noncomputable def bidiagonalization_boundary_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n)
    (hooks : BidiagonalizationBoundaryDescentHooks oracle) :
    RectStrategyData 𝕜 (BidiagonalizationFixedRightHead_P 𝕜) :=
  mkRectStrategyData
    (bidiagonalization_boundary_strategy_core 𝕜 oracle)
    (bidiagonalization_boundary_strategy_proof oracle hooks)

/-- The rectangular induction driver for fixed-right-head unitary upper
bidiagonalization, combining the empty-axis base case with the strategy and descent
laws for the given boundary step oracle. Its target includes the empty-column alternative. -/
noncomputable def bidiagonalization_boundary_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n)
    (hooks : BidiagonalizationBoundaryDescentHooks oracle) :
    RectSubtypeInductionInstance 𝕜 :=
  mkRectSubtypeInductionInstanceFromStrategy
    (BidiagonalizationFixedRightHead_P 𝕜)
    bidiagonalization_fixedRightHead_base_univ
    (bidiagonalization_boundary_strategy_data oracle hooks)

/-- A step oracle on nonempty finite ordered axes, together with its transport and
lower-right block lifting laws, gives a factorization `A = U * B * Vᴴ` with unitary
`U` and `V` and upper bidiagonal `B`. -/
theorem exists_unitary_bidiagonalization_framework
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationStepOracle 𝕜 p q)
    (hooks : BidiagonalizationDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n 𝕜) :
    HasUnitaryBidiagonalization A := by
  have hP :
      (bidiagonalization_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := bidiagonalization_framework_inst oracle hooks) A
  exact hP

/-- Given a boundary step oracle on nonempty finite ordered axes and its transport
and lower-right block lifting laws, either the column type of `A` is empty or `A`
admits a unitary upper bidiagonalization whose right factor fixes the least column
coordinate. -/
theorem exists_unitary_bidiagonalization_fixedRightHead_framework
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationBoundaryStepOracle 𝕜 p q)
    (hooks : BidiagonalizationBoundaryDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n 𝕜) :
    BidiagonalizationFixedRightHead_P 𝕜 (RectUniverse.ofMatrix A) := by
  have hP :
      (bidiagonalization_boundary_framework_inst oracle hooks).P
        (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := bidiagonalization_boundary_framework_inst oracle hooks) A
  exact hP

/-- A boundary step oracle on nonempty finite ordered axes, together with its
fixed-right-head transport and lower-right block lifting laws, gives a unitary upper
bidiagonalization of `A`, including when the column type is empty. -/
theorem exists_unitary_bidiagonalization_boundary_framework
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationBoundaryStepOracle 𝕜 p q)
    (hooks : BidiagonalizationBoundaryDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n 𝕜) :
    HasUnitaryBidiagonalization A := by
  exact bidiagonalization_P_of_fixedRightHead_P 𝕜 (RectUniverse.ofMatrix A)
    (exists_unitary_bidiagonalization_fixedRightHead_framework oracle hooks A)

/-- A step oracle on nonempty finite ordered axes suffices for a unitary upper
bidiagonalization of `A`. The transport and lower-right block lifting laws follow
from the oracle. -/
theorem exists_unitary_bidiagonalization_oracle
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationStepOracle 𝕜 p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n 𝕜) :
    HasUnitaryBidiagonalization A := by
  exact exists_unitary_bidiagonalization_framework oracle
    (bidiagonalization_descent_hooks oracle) A

/-- A boundary step oracle on nonempty finite ordered axes suffices for a unitary
upper bidiagonalization of `A` via the fixed-right-head descent strategy. -/
theorem exists_unitary_bidiagonalization_boundary_oracle
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationBoundaryStepOracle 𝕜 p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n 𝕜) :
    HasUnitaryBidiagonalization A := by
  exact exists_unitary_bidiagonalization_boundary_framework oracle
    (bidiagonalization_boundary_descent_hooks oracle) A

/-- A real step oracle on nonempty finite ordered axes gives a factorization
`A = U * B * Vᵀ` with orthogonal `U` and `V` and upper bidiagonal `B`. -/
theorem exists_orthogonal_bidiagonalization_oracle
    (oracle :
      ∀ {p q : Type u} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
        [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q],
        BidiagonalizationStepOracle ℝ p q)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℝ) :
    HasOrthogonalBidiagonalization A := by
  exact hasOrthogonalBidiagonalization_of_hasUnitary
    (exists_unitary_bidiagonalization_oracle oracle A)

end MatDecompFormal.Instances
