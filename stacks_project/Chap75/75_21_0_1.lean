/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

/- 75.21.0.1: a commutative square of algebraic spaces and a morphism
L(g')^* K ⟶ K' induce at every geometric point and degree the canonical map
from H^i(K_{x̄} ⊗ᴸ_{𝒪_{Y,ȳ}} 𝒪_{Y',ȳ'}), extended from
𝒪_{X,x̄} ⊗[𝒪_{Y,ȳ}] 𝒪_{Y',ȳ'} to 𝒪_{X',x̄'}, to H^i(K'_{x̄'}). -/

