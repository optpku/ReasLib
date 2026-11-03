/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.TensorReconstruction
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Theorem 106.16.8. A right exact tensor functor from coherent modules on a
Noetherian algebraic stack with affine diagonal to finite modules over a
Noetherian ring comes from an essentially unique absolute morphism. -/

