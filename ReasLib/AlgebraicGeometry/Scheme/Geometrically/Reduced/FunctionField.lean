/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.FieldTheory.Separable.Generated.Properties

/-!
# Function-Field Criterion for Geometric Reducedness

This leaf relates geometric reducedness of a variety to separability of its
function field over the base field.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The function field of `X`, with the scalar structure induced by `X → Spec k`, is
separable over `k`. -/
def functionFieldIsSeparableOver (X : SchemeOverField k) [Variety X] : Prop :=
  @Algebra.IsSeparableOver k X.left.functionField _ _ (functionFieldAlgebra X)

end AlgebraicGeometry.SchemeOverField
