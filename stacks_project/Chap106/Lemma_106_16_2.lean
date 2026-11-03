/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.QCoh.AffineTensor
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Limits FiberedCategoryOver.Groupoids
open scoped Bicategory TensorProduct

universe u

/- Lemma 106.16.2. A right exact tensor functor preserving direct sums,
evaluated on modules pushed forward from an affine scheme, is tensoring with
the evaluated structure algebra via the canonical coordinate-ring map. -/

