/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.TensorAlgebra.Adjunction
import StacksCheckRecall

/-!
# Tensor, symmetric, and exterior algebras of directed colimits

@stack 00DQ
-/

@[expose] public section

@[stacks 00DQ "(1), canonical tensor-algebra functor"]
#check @AlgCat.tensorAlgebra

@[stacks 00DQ "(2), symmetric-algebra functor"]
#check @CommAlgCat.symmetricAlgebra

@[stacks 00DQ "(3), exterior-algebra functor"]
#check @AlgCat.exteriorAlgebra

universe u v

open CategoryTheory Limits

section

variable (R : Type u) [CommRing R]
variable (I : Type v) [Preorder I] [IsDirectedOrder I]

end
