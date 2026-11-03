/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Integral.Approximation.OverOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 70.16.2: an integral morphism `f : X ⟶ Y` of algebraic spaces over a
scheme `S`, with `Y` quasi-compact and quasi-separated, and a quasi-compact
open immersion `ι : V ⟶ Y` such that `f⁻¹V ⟶ V` is finite and of finite
presentation, realises `X` as a directed inverse limit of algebraic spaces
`Xᵢ` over `Y` whose structure maps `Xᵢ ⟶ Y` are finite and of finite
presentation and such that each comparison `f⁻¹V ⟶ Xᵢ⁻¹V` is an
isomorphism. -/

