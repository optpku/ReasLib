/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup
open scoped AlgebraicGeometry CategoryTheory.MonObj

universe u

/- Example 78.7.1 (Multiplicative group algebraic space) (1): the multiplicative group over
`B` is a group algebraic space in the slice `Over B`. -/

/- Example 78.7.1 (Multiplicative group algebraic space) (2): its functor of points is the
product describing `B ×_S 𝔾ₘ[S]`. -/

/- Example 78.7.1 (Multiplicative group algebraic space) (3): morphisms over `B` from a scheme `T`
to `asOver B` are the group of global units `Γ(T.left, ⊤)ˣ`. -/

/- Example 78.7.1 (Multiplicative group algebraic space) (4): this equivalence is natural in
scheme-valued test objects over `B`, with pullback on global units. -/

/- Example 78.7.1 (Multiplicative group algebraic space) (5): here `𝔾ₘ[S]` is the multiplicative
group scheme over `S`. -/

