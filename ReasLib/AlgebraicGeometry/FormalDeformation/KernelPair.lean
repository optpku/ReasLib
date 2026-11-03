/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.KernelPair
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationFunctor
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.ExactSequence

/-!
# Deformation functors and the tangent sequence of a kernel pair

The kernel pair of a morphism from a deformation functor to a deformation category
is a deformation functor. Its tangent space receives the infinitesimal automorphisms
of the category, with image the kernel of the two tangent projections.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor
open Functor.Fiber

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
