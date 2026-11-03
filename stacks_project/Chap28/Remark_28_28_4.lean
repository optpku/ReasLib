/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Associated.Multiplication
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Remark 28.28.4: for an ample invertible module and its section-ring projective morphism,
the normalized pullback comparison for associated twisted-section sheaves carries canonical
multiplication by an integral twist to the tensor product of the two comparison components. -/

