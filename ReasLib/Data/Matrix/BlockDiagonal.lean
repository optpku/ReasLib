/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Data/Matrix/Block.lean
-/

module

public import Mathlib.Data.Matrix.Block
public import ReasLib.Logic.Equiv.ProdFiber

/-! # Block diagonal matrices -/

@[expose] public section

/-- The `i`-th square block (along the second-projection partition) of `blockDiagonal M`
is `M i`, reindexed by `Equiv.fiberSnd m i` on each side. -/
@[simp] theorem Matrix.toSquareBlock_blockDiagonal
    {m o R : Type*} [DecidableEq o] [Zero R] (M : o → Matrix m m R) (i : o) :
    (blockDiagonal M).toSquareBlock Prod.snd i =
      (M i).reindex (Equiv.fiberSnd m i) (Equiv.fiberSnd m i) := ext fun p q ↦ by
  simp [Matrix.toSquareBlock_def, blockDiagonal_apply, p.2, q.2]
