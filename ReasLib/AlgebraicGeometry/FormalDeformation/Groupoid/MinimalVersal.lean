/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.AssociatedMorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Minimality
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothKernelPair
public import ReasLib.AlgebraicGeometry.FormalDeformation.ProrepresentableKernelPair
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Existence
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.MinimalVersal
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger

/-!
# Minimal versal presentations

Finite-dimensional tangent and infinitesimal-automorphism spaces give a minimal
versal formal object and a minimal smooth prorepresentable kernel-pair presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CompleteLocalAlgCat ArtinianLocalAlgCat
open CofiberedCategoryOver.Groupoids Functor
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors

end
