/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.Splitting.TFAE
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct

universe u v

section

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A]

-- Local instance justification (noncanonical choice): select the right extension-field action; global registration conflicts with the left action when the tensor factors coincide.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/- Theorem 59.61.1: finite central simplicity is equivalent to the standard
six-way splitting and matrix-algebra characterizations. -/

end

end
