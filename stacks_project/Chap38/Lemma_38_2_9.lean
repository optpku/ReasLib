/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Henselization
import StacksCheckRecall

open AlgebraicGeometry
open scoped TensorProduct TensorProduct.Right

universe u v w

@[expose] public section

/- Lemma 38.2.9: weak association of a quasi-coherent module at a scheme point is
equivalent to weak association of the stalk maximal ideal before scalar extension,
after henselization, and after strict henselization. -/

