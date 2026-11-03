/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeneralLinear

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.GeneralLinear
open scoped CategoryTheory.MonObj

universe u

/- Example 78.7.4 (General linear group algebraic space) (1): the group algebraic space
`GLₙ,B` over an algebraic space `B` over a scheme `S` is the fibre product `B ×_S GLₙ,S`,
as the group object `groupSpace B n` in `Over B`. -/

/- Example 78.7.4 (General linear group algebraic space) (2): morphisms over `B` from a scheme `T`
to `asOver B n` are multiplicatively equivalent to invertible `n × n` matrices
`Matrix.GeneralLinearGroup (ULift (Fin n)) Γ(T.left, ⊤)`. -/

/- Example 78.7.4 (General linear group algebraic space) (3): the represented matrix-valued
functor is natural under precomposition by a morphism of schemes over `S`, with entries pulled
back by the induced map on global sections. The source writes `𝔾ₘ,S` but cites the general-linear
group-scheme example, so the displayed `GLₙ,S` construction is the intended one. -/

