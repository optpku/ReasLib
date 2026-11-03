/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

/- Definition 73.7.1: let `S` be a scheme, and let `X` be an algebraic space over `S`.
An fppf covering of `X` is a family of morphisms `{fᵢ : Xᵢ ⟶ X}` of algebraic spaces
over `S` such that each `fᵢ` is `Flat` and `LocallyOfFinitePresentation` and such that
`|X| = ⋃ᵢ |fᵢ|(|Xᵢ|)`, i.e., the morphisms are jointly surjective. -/

