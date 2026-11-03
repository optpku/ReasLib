/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.Automorphism

import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

/- Lemma 57.12.5: for a field `k` and a proper regular `k`-scheme `X`, a `k`-linear exact
endofunctor `F` of `PerfectDerived X` that is isomorphic to the identity on every coherent
`𝒪_X`-module of support dimension `0` is sibling to some `F'` of the form
`M ↦ Lf^* M ⊗^L L`, for an automorphism `f` of `X` over `k` that induces the identity on
the underlying topological space and an invertible `𝒪_X`-module `L`. -/

end
