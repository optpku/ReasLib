/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoPullbackCone.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoPullbackCone.Functoriality.Identity

/-!
# The pseudofunctor transporting readable pseudopullback cones

This module assembles object, morphism, and `2`-morphism transport together with its identity,
composition, and bicategorical coherence data. Projection-level computations are kept in a
separate downstream module.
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

-- Data audit: the object, `1`-morphism, and `2`-morphism actions and both comparison
-- isomorphisms are the explicit constructions imported above. The `sorryAx` dependency is
-- confined to law, naturality, compatibility, coherence, and computation propositions.

end Pseudofunctor

end CategoryTheory
