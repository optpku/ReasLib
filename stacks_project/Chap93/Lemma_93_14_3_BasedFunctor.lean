/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Henselization.Smooth

/-!
# Pair henselization as a morphism of deformation categories

The canonical based functor and its underlying-functor identities.
-/

public section

open CategoryTheory Functor RingPairCat
open scoped BasedFunctor

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (P : Type u) [CommRing P] [Algebra k P] (J : Ideal P)
variable [henselianPairInclusion.IsRightAdjoint]

end
