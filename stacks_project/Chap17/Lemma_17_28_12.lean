/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
import StacksCheckRecall

@[expose] public section

/-! Lemma 17.28.12 (08RU): a commutative square of ringed spaces determines a canonical
comparison f^* Ω[X/S] ⟶ Ω[X'/S']; its adjoint sends d[X/S](t) to d[X'/S'](f^♯ t), and this
property uniquely characterizes the comparison. -/

#check @AlgebraicGeometry.RingedSpace.Hom.Differentials.comparisonSection

#check @AlgebraicGeometry.RingedSpace.Hom.Differentials.IsComparison

