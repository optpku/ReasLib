/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally surjective morphisms of presheaves

This leaf packages local surjectivity of type-valued presheaf morphisms as a
`MorphismProperty`.  The package is the topology-relative input used by generic
hypercovering constructions.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- Definition 25.6.1 (Tag 09VU): the morphism property of locally surjective
type-valued presheaf maps for a Grothendieck topology. -/
@[stacks 09VU "locally surjective presheaf morphisms"]
def locallySurjective (J : GrothendieckTopology C) :
    MorphismProperty (Cᵒᵖ ⥤ Type w) :=
  fun _ _ f ↦ IsLocallySurjective J f

namespace locallySurjective

end locallySurjective

end CategoryTheory.Presheaf
