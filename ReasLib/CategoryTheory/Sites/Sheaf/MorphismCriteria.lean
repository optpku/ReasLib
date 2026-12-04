/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local surjectivity and epimorphisms of sheaves

This module re-exports the theory of locally surjective morphisms on a Grothendieck site.
A morphism is locally surjective when each target section has a preimage after restriction
along every arrow in some covering sieve. For sheaves of types, this is equivalent to
being an epimorphism. The exports also include local surjectivity of the canonical map
from a presheaf to its sheafification.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F G : Sheaf J (Type w)}

end CategoryTheory.Sheaf
