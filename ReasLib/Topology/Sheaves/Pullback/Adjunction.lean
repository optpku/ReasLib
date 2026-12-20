/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Functors

/-!
# Inverse and direct images of sheaves of sets

For a continuous map `f : X ⟶ Y`, the inverse image of a sheaf of sets on `Y`
is a sheaf on `X`. A morphism from the inverse image of `F` to a sheaf `G` on
`X` corresponds naturally to a morphism from `F` to the direct image of `G`.
`TopCat.Sheaf.typesPullbackPushforwardAdjunction` specializes the general
sheaf pullback–pushforward adjunction to sheaves of sets.
-/

@[expose] public section

open CategoryTheory TopCat

universe u

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The inverse-image functor on sheaves of sets is left adjoint to direct image. -/
noncomputable def typesPullbackPushforwardAdjunction :
    pullback (Type u) f ⊣ pushforward (Type u) f :=
  pullbackPushforwardAdjunction (Type u) f

end TopCat.Sheaf
