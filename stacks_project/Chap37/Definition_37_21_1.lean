/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Regular
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory
open AlgebraicGeometry

/- Definition 37.21.1 (1): a scheme morphism is regular at `x` exactly when it is
flat at `x` and its residue-field fibre is geometrically regular at the distinguished
point `f.asFiber x`. -/

/- Definition 37.21.1 (2): for a morphism with locally Noetherian fibres,
regularity is equivalent to regularity at every source point. -/

