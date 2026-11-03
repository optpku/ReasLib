/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.Stalk
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived
open scoped AlgebraicGeometry

noncomputable section

universe u

/- 43.22.1.1: if the restriction of a flat proper morphism to `V` is finite near
`ξ`, then the stalk at `ξ` of the pushforward of
`Tor i 𝒪V (pullback f 𝒪W)` is isomorphic to the stalk of
`Tor i (pushforward f 𝒪V) 𝒪W`. -/

