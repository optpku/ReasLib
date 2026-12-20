/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vertical morphisms over a base

For an arbitrary functor `p : E ⥤ B`, this module packages the morphisms of `E` lying over an
identity of `B` as a `MorphismProperty`.  The definition uses mathlib's endpoint-aware
`Functor.IsHomLift`, so it does not expose definitional equalities between base objects.
-/

@[expose] public section

universe uB uE uE' vB vE vE'

namespace CategoryTheory
namespace Functor

variable {B : Type uB} {E : Type uE}
variable [Category.{vB} B] [Category.{vE} E]

/-- Definition 4.32.1 (Stacks 003Y): the morphism property consisting of arrows that lie over
an identity morphism of the base. -/
@[stacks 003Y "vertical morphisms over identities"]
def verticalMorphisms (p : E ⥤ B) : MorphismProperty E :=
  fun {_ _} f ↦ ∃ U : B, p.IsHomLift (𝟙 U) f

namespace verticalMorphisms

variable {E' : Type uE'} [Category.{vE'} E']

end verticalMorphisms

end Functor
end CategoryTheory
