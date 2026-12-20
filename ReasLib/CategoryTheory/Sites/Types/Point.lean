/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Types
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Topology.Sheaves.PUnit

/-!
# The canonical point of the jointly-surjective site on types

The canonical point is deliberately modeled with the strict identity fiber.
This avoids replacing downstream definitional equalities by merely natural
isomorphisms to the generic local-site point.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite Functor

universe w

namespace CategoryTheory.GrothendieckTopology.Point

namespace TypesPoint

/-- The strict identity fiber functor of the canonical point of the site of types. -/
abbrev fiber : Type w ⥤ Type w := 𝟭 _

end TypesPoint

namespace TypesPoint

end TypesPoint

end CategoryTheory.GrothendieckTopology.Point
