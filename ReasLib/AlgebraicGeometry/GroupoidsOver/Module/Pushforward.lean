/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek

/-!
# Module pushforward on associated sites

Pushforward is computed by compatible families over structured arrows. Higher
direct images are the right derived functors of this module-sheaf functor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

namespace ModulePushforward

end ModulePushforward

variable (f : X ⟶ Y) (τ : StandardTopology)

end AlgebraicGeometry.GroupoidsOver
