/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.GenericScaling
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

/- Remark 40.10.11 (1): Restricting the standard scaling-action groupoid on `𝔸¹_ℚ`
to the generic point `Spec(ℚ(x))` gives the explicit groupoid `GenericScaling.groupoid`. -/

/- Remark 40.10.11 (2): The object scheme of the restricted groupoid is `Spec(ℚ(x))`. -/

/- Remark 40.10.11 (3): The arrow scheme has the affine presentation
`Spec(ℚ(x)[y][1/P(xy) | 0 ≠ P ∈ ℚ[T]])`. -/

/- Remark 40.10.11 (4): The arrow scheme has topological Krull dimension one. -/

/- Remark 40.10.11 (5): The stabilizer of the generic point has topological Krull dimension
zero. -/

/- Remark 40.10.11 (6): The arrow scheme and stabilizer have unequal topological Krull
dimensions. -/

/- Remark 40.10.11 (7): The source and target maps are not both locally of finite type. -/

