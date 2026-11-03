/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Cohomology
import StacksCheckRecall

/-!
# Exercise 111.43.5

A finite locally free degree-2 morphism of integral schemes, with 2 invertible
on the target, splits the structure-sheaf unit map and therefore injects
structure-sheaf cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Exercise 111.43.5 (1): if `f : X ⟶ Y` is finite locally free of degree 2, `X` and `Y`
are integral schemes, and `2` is invertible in `Γ(Y, ⊤)`, then the `𝒪_Y`-module map
`SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom : 𝒪_Y ⟶ f_* 𝒪_X` has a
left inverse. -/

/- Exercise 111.43.5 (1): there is an `𝒪_Y`-module map `τ : f_* 𝒪_X ⟶ 𝒪_Y` retracting
`SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom`. -/

/- Exercise 111.43.5 (2): under the same hypotheses, `structureSheafCohomologyMap f n :
H^n(Y, 𝒪_Y) ⟶ H^n(X, 𝒪_X)` is injective for every `n`. The invertibility of `2` is
essential: there exist finite locally free degree-2 morphisms of integral schemes for
which the degree-1 map is not injective. -/

