/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.Algebra.Module.LinearMap.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Operations
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback

/-!
# Tangent algebra of deformation functors

The dual-number cogroup operations induce vector-space operations on the values of
a deformation functor. Natural transformations induce linear maps on these values.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat

universe u v

namespace CategoryTheory.Functor

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

variable {F} 

end CategoryTheory.Functor
