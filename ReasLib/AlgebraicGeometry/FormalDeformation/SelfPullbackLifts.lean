/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SelfPullbackComparison
public import ReasLib.CategoryTheory.Fibered.Lifts.BaseIso
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory

/-!
# Lifts along the self-pullback comparison

The residue-plus-difference isomorphism identifies lift classes over a self-pullback
with lift classes over the corresponding square-zero pullback.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor IsLocalRing

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
