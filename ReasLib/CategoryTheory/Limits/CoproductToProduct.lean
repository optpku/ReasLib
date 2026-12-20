/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The Canonical Map from a Coproduct to a Product

@stack 02FT

For a family in a category with zero morphisms, coproduct projections and product lifts define a
canonical diagonal comparison from its coproduct to its product.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {I : Type w} (X : I → C) [HasCoproduct X] [HasProduct X]

-- Local instance justification (noncanonical choice): `Sigma.π` requires decidable equality on
-- the index type; the comparison is noncomputable and does not expose this choice.
local instance indexDecidableEq : DecidableEq I := Classical.decEq I

/-- The canonical diagonal morphism from the coproduct of a family to its product. -/
@[stacks 02FT "canonical coproduct-to-product comparison"]
def coproductToProduct : (∐ X) ⟶ ∏ᶜ X :=
  Pi.lift fun i ↦ Sigma.π X i

end CategoryTheory.Limits
