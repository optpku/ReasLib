/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.EulerFactor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u v

noncomputable section

/- Remark 64.19.2: the indeterminate `T` in an L-function Euler factor is read as
`t ^ finiteFieldRank k p`, where `p ^ finiteFieldRank k p = Fintype.card k` by
`FiniteField.pow_finrank_eq_card`. After this `PowerSeries.expand`, the local factor
`LinearMap.eulerFactor φ (X.hom.residueDegree x)` equals
`LinearMap.eulerFactor φ (Module.finrank (ZMod p) (X.left.residueField x))`,
so the definitions do not depend on the size of the finite ground field. -/

