/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.LinearMap.Prod
public import Mathlib.Algebra.Module.TransferInstance
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Functor
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid
public import ReasLib.CategoryTheory.Groupoid.Quotient
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms

/-!
# Deformation invariants of smooth groupoid quotients

The quotient of a smooth groupoid of deformation functors is a deformation category.
Its tangent space is the cokernel of the difference of the source and target
differentials, and its infinitesimal automorphisms form the kernel of their product.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor Fiber

universe u w

namespace CategoryTheory.GroupoidInFunctors

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end CategoryTheory.GroupoidInFunctors
