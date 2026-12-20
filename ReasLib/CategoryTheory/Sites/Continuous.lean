/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Pushforward along a continuous functor of sites

A continuous functor `u : C ⥤ D` from the site `(C, J)` to the site `(D, K)`
pushes sheaves on `(D, K)` forward to sheaves on `(C, J)`.
Forgetting the sheaf condition after pushforward gives the same functor as forgetting
it first and then precomposing the underlying presheaves with `u.op`.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w t

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Forgetting the sheaf condition after continuous pushforward is precomposition
of the underlying presheaf with the opposite functor. -/
theorem sheafPushforwardContinuous_comp_sheafToPresheaf
    (u : C ⥤ D) (A : Type w) [Category.{t} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] :
    u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A =
      sheafToPresheaf K A ⋙ (CategoryTheory.Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op := rfl

end CategoryTheory.Functor
