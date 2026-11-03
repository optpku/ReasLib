/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.BaseChange

/-!
# Glueing algebraic spaces of finite presentation near a closed point

If `s ∈ S` is a closed point and `U = S \ {s} → S` is quasi-compact, base change
gives an equivalence from algebraic spaces of finite presentation over `S` to the
2-fibre product of those over `U` and over `Spec(𝒪_{S,s})` above those over
`V = Spec(𝒪_{S,s}) \ {s}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoricalPullback
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver
