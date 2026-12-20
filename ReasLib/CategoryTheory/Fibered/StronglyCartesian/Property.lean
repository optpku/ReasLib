/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# The strongly cartesian morphism property

This module packages strong cartesianness over the image of a morphism as a
`MorphismProperty`.  It is the neutral owner used by wide subcategories, localizations, and any
construction that pulls the property back along a functor.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory
namespace Functor.IsStronglyCartesian

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

/-- The morphism property on `S` consisting of arrows that are
strongly cartesian over their image under `p`. -/
@[stacks 02XK "strongly cartesian morphisms over their images"]
abbrev property (p : S ⥤ C) : MorphismProperty S :=
  fun {_ _} φ ↦ p.IsStronglyCartesian (p.map φ) φ

end Functor.IsStronglyCartesian
end CategoryTheory
