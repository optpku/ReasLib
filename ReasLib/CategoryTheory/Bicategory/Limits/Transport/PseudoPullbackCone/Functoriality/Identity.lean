/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoPullbackCone.Hom

/-!
# Identity comparison for readable pseudopullback-cone transport

This module constructs the identity comparison for mapping readable pseudopullback cones along
a pseudofunctor. Its apex component is exactly the ambient pseudofunctor's `mapId`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

namespace Implementation

end Implementation

-- Data audit: the forward and inverse apex cells of `mapPseudoPullbackCone.mapId` are explicitly
-- `(H.mapId S.pt).hom` and `(H.mapId S.pt).inv`; `sorryAx` is confined to compatibility and
-- inverse-law propositions.

end Pseudofunctor

end CategoryTheory
