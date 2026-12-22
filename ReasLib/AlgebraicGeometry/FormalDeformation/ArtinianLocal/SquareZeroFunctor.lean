/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section

/-!
# Square-zero extensions as a functor of finite `k`-modules

The assignment `V ↦ k[V]` is the functor `FGModuleCat k ⥤ ArtinianLocalAlgCat Λ k`
sending a finite-dimensional `k`-vector space to the trivial square-zero extension
`TrivSqZeroExt k V` in `C_Λ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable (Λ k)

variable {Λ k}

/-- Addition `V × V →ₗ[k] V` as a linear map. -/
def squareZeroAddMap (V : Type u) [AddCommGroup V] [Module k V] : V × V →ₗ[k] V :=
  LinearMap.fst k V V + LinearMap.snd k V V

end ArtinianLocalAlgCat
