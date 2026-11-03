/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cocontinuous site functors with adjoints

This leaf records the canonical descriptions of the direct and inverse image
functors induced by a cocontinuous functor of sites that is equipped with an
adjoint. The declarations are independent of a particular slice-site or
descent presentation.
-/

@[expose] public section

open CategoryTheory Functor Opposite

noncomputable section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace IsLeftAdjoint

end IsLeftAdjoint

namespace IsRightAdjoint

end IsRightAdjoint

namespace CocontinuousPushforward

variable {u : C ⥤ D} {v : D ⥤ C}

end CocontinuousPushforward

namespace CocontinuousPullback

variable {u : C ⥤ D} {v : D ⥤ C}

end CocontinuousPullback

end CategoryTheory.Functor
