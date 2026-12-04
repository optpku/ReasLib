/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal

/-!
# Étale morphisms and étale-smooth locality

This module re-exports the framework for studying morphism properties of
algebraic spaces étale-smooth locally on source and target. Its comparison
map sends the upper-left space of a commutative square to the fibre product.
The locality conditions use stability under étale precomposition and smooth
base change, and test the property on squares with smooth target maps and
étale comparison maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
