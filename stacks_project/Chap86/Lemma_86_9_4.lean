/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing.EtaleCovering
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open CategoryTheory CategoryTheory.Limits

universe u v

/- Lemma 86.9.4: let `S` be a scheme. Let `f : X ⟶ Y` be a proper, flat morphism of
algebraic spaces which is of finite presentation. Let `(ω, τ)` be a pair consisting of
a `Y`-perfect object of `D(𝒪_X)` and a map `τ : Rf_* ω ⟶ 𝒪_Y`. Assume there are
cartesian diagrams with `Y_i` affine such that `{g_i : Y_i ⟶ Y}` is an étale covering
and isomorphisms of pairs `(ω|_{X_i}, τ|_{Y_i}) ⟶ (a_i(𝒪_{Y_i}), Tr_{f_i})` as in
Definition 86.9.1. Then `(ω, τ)` is a relative dualizing complex for `X` over `Y`. -/

