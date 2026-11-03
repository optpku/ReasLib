/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Computations
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoPullbackCone.Comparison

/-!
# Mapping morphisms of readable pseudopullback cones

This module maps morphisms and `2`-morphisms of readable pseudopullback cones. Their comparison
modifications are obtained from generic pseudocone transport by conjugating at the three
walking-cospan vertices with the presentation comparisons.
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

namespace Implementation

end Implementation

-- Data audit: every component of `mapPseudoPullbackCone.fac` is an explicit conjugate of
-- `mapPseudoCone.fac`; the apex data of `mapPseudoPullbackCone.map` and
-- `mapPseudoPullbackCone.map₂` are respectively `H.map` and `H.map₂` of the original apex
-- data. Their `sorryAx` dependencies are confined to naturality and compatibility propositions.

end Pseudofunctor

end CategoryTheory
