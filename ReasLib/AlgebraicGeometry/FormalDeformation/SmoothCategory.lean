/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic

/-!
# Smooth categories cofibered in groupoids

The absolute smoothness property of a category cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` and its lifting characterization.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type w} [Category.{v} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
