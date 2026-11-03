/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Functor
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Types
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass

/-!
# Tangent-space module structure and tensor comparison

If `F-bar` satisfies Schlessinger's (H2), the fibrewise isomorphism-class value
`F-bar(k[ε])` carries a natural `k`-vector space structure, and the values
`F-bar(k[V])` compare with `F-bar(k[ε]) ⊗[k] V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits
open ArtinianLocalAlgCat
open FGModuleCat
open scoped TensorProduct

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

variable {F : Type v} [Category.{w} F]

variable (V : FGModuleCat.{u} k)

end CategoryTheory.Functor
