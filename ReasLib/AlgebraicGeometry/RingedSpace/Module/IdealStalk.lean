/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Defs
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Ideals from maps into the structure module

Any morphism from a module sheaf to the structure module induces a linear map from its stalk to
the stalk ring.  Its range is an ideal.  This generic owner is then specialized to subobjects of
the structure module without choosing new stalk representatives.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace ModuleStalkImage

end ModuleStalkImage

end AlgebraicGeometry.RingedSpace
