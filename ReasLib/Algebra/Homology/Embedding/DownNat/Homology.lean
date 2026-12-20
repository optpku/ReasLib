/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of the standard chain-to-cochain extension

The embedding `ComplexShape.embeddingDownNat` places a natural chain degree `n` in cochain
degree `-(n : ℤ)`.  This leaf exposes the corresponding homology comparison independently of
any differential graded algebra or filtration construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The homology of a natural chain complex, viewed after extension by zero in cochain degrees,
is canonically its homology in degree `n`. -/
@[stacks 0FP8 "homology of the standard chain-to-cochain extension"]
noncomputable def extendDownNatHomologyIso
    (K : ChainComplex C ℕ) (n : ℕ)
    [K.HasHomology n]
    [(K.extend ComplexShape.embeddingDownNat).HasHomology (-(n : ℤ))] :
    (K.extend ComplexShape.embeddingDownNat).homology (-(n : ℤ)) ≅ K.homology n :=
  K.extendHomologyIso ComplexShape.embeddingDownNat (j := n)
    (j' := -(n : ℤ)) rfl

end ChainComplex
