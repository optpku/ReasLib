/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Groupoid.KernelPair.Quotient
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Smooth kernel-pair presentations

A smooth morphism from a set-valued functor to a category cofibered in groupoids
has a smooth kernel-pair groupoid. If its residue-fibre functor is essentially
surjective, the canonical morphism from the kernel-pair quotient is an equivalence.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
