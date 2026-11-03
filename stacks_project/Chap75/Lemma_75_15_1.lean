/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Extension.Support
public import stacks_project.Chap67.Remark_67_12_5_Opens
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 75.15.1: on a quasi-compact quasi-separated algebraic space `X` over a
scheme `S`, a map `α : P ⟶ E|_W` from a perfect object of `D(𝒪_W)` supported on
`T ∩ W` extends to a map `β : R ⟶ E` from a perfect object of `D(𝒪_X)` supported
on `T`, so that `P` is a direct summand of `R|_W` in `D(𝒪_W)` compatible with `α`
and `β|_W`. -/

