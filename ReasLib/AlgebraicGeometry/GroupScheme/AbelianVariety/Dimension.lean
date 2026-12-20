/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic

/-!
# Dimensions of abelian varieties
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]

/-- The dimension of an abelian variety, as a natural number. -/
noncomputable def dimension (A : SchemeOverField k) [GrpObj A]
    [AlgebraicGeometry.AbelianVariety A] : ℕ :=
  ENat.toNat ((topologicalKrullDim A.left).unbotD 0)

end AlgebraicGeometry.AbelianVariety
