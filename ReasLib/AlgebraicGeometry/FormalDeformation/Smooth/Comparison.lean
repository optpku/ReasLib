/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.SmallExtension
public import ReasLib.CategoryTheory.Cofibered.Comparison

/-!
# Smoothness via essential surjectivity of the mixed fibre comparison

A morphism of categories cofibered in groupoids is smooth if and only if the
comparison functor into the fibrewise categorical pullback is essentially
surjective along surjections, equivalently along small extensions.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w v' w'

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
