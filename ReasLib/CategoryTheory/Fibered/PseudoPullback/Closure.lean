/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic

/-!
# Closure under explicit based pseudo-pullbacks

This module owns the closure hypotheses for the chosen
`BasedCategory.PseudoPullback` construction.  They are deliberately named below that explicit
model: closure under an arbitrary bicategorical bilimit has a different invariant formulation.

The object-property class is for arbitrary based cospan legs.  The hom-property class is the
relative variant for selected legs in a locally induced bicategory.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback.ObjectProperty

end BasedCategory.PseudoPullback.ObjectProperty

namespace BasedCategory.PseudoPullback.HomProperty

variable {P : CategoryTheory.ObjectProperty
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable (Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1))

/- Proof strategy: apply
`BasedCategory.PseudoPullback.ObjectProperty.IsClosedUnder.pseudoPullback_mem` to the three
selected-object witnesses; arbitrary-leg closure does not need the selected-leg witnesses. -/

end BasedCategory.PseudoPullback.HomProperty

end CategoryTheory
