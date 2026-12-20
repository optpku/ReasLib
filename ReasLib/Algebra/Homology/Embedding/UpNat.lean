/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import ReasLib.Algebra.Homology.ComplexShapeSigns
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Tactic.CrossRefAttribute

/-!
# The embedding of natural chain degrees into integer chain degrees

The natural chain-degree embedding includes `down ℕ` in `down ℤ`.  Its underlying embedding is
Mathlib's `ComplexShape.embeddingUpNat.op`, with the source and target ascribed to the canonical
chain shapes so typeclass search sees the intended tensor signs and truncation direction.  This
file owns its monoidal structure and the homology comparison for complexes strictly supported on
its image, including the boundary degree `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ComplexShape

/-- The canonical embedding of natural chain degrees into integer chain degrees. -/
@[stacks 09PQ "natural chain degrees inside integer chain degrees"]
def embeddingDownNatInt :
    ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ComplexShape.embeddingUpNat.op

namespace embeddingDownNatInt

end embeddingDownNatInt

end ComplexShape

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasZeroObject C] [CategoryWithHomology C]

/-- A nonnegative integer-indexed chain complex is one strictly supported on its natural-degree
embedding. -/
@[stacks 09PQ "nonnegative support of an integer chain complex"]
abbrev IsNonnegative (K : ChainComplex C ℤ) : Prop :=
  K.IsStrictlySupported ComplexShape.embeddingDownNatInt

end ChainComplex

