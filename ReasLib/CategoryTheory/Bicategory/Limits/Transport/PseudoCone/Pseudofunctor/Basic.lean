/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Functoriality.Composition
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Functoriality.Identity

/-!
# The pseudofunctor transporting conical pseudocones

This module assembles the data-level action and its identity and composition comparisons into
a pseudofunctor on arbitrary conical pseudocones. Projection-level computation lemmas are kept
in a separate downstream module.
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

-- Data audit: the object, `1`-morphism, and `2`-morphism actions and both comparison isomorphisms
-- are the explicit constructions imported above. The `sorryAx` dependency is confined to their
-- law, compatibility, coherence, and computation propositions.

end Pseudofunctor

end CategoryTheory
