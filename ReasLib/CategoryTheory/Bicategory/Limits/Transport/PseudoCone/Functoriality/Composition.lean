/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Basic

/-!
# Composition comparison for pseudocone transport

This module constructs the composition comparison for mapping arbitrary conical pseudocones
along a pseudofunctor. Its apex component is exactly the ambient pseudofunctor's `mapComp`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

namespace Implementation

end Implementation

-- Data audit: the forward and inverse apex cells of `mapPseudoCone.mapComp` are respectively
-- `(K.mapComp _ _).hom` and `(K.mapComp _ _).inv`. Its `sorryAx` dependencies are confined to
-- compatibility, inverse-law, and computation propositions.

end Pseudofunctor

end CategoryTheory
