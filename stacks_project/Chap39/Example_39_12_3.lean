/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Spec.GradedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.GradedEquivariant
import StacksCheckRecall

universe u

/- Example 39.12.3 (1): An integer grading on `A` induces a `Gₘ`-action on `Spec A`. -/

/- Companion recall: on a homogeneous element of degree `n`, the induced coaction on the
coordinate ring of `Spec A` has source-order formula `f ⊗ₜ T n`. -/
#check AlgebraicGeometry.GradedSpec.coaction_sourceFormula

/- Example 39.12.3 (2): A graded `A`-module gives an equivariant affine tilde module. -/

/- Companion recall: on a homogeneous graded-module element, the induced linearization carries
the same source-order weight formula. -/

