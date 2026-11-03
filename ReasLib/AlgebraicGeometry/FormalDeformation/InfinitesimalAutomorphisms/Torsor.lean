/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.TangentComparison
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Module
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SelfPullbackComparison

/-!
# Free transitive Aut-fibre action of `Inf_{x0}(F) ⊗[k] I`

If `p` is cofibered in groupoids and satisfies (RS), and `φ : x' ⟶ x` lies over a
surjection `f : A' ⟶ A` whose kernel `I` is annihilated by `m_{A'}`, the composite
of the automorphism-functor (RS) comparison, `selfPullbackIso`, and the square-zero
pullback yields an action of the identity fibre of `autFunctor` at `k[I]` on
`Inf(x'/x)`. Transporting along the tensor comparison identifies the acting group
with `Inf_{x0}(F) ⊗[k] I`.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits
open Functor Fiber Chosen ArtinianLocalAlgCat IsLocalRing
open scoped TensorProduct

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A' A : ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor




end CategoryTheory.Functor
