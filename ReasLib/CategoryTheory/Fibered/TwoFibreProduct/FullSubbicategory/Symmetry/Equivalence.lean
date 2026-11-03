/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Symmetry.Swap
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Swap equivalences for full-subbicategory two-fibre products

The ordinary explicit pseudo-pullback swap equivalence is lifted through the generic
full-subbicategory equivalence constructor. No unit, counit, or triangle data are rebuilt here.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

variable {X Y S : P.FullSubbicategory}

/- Data audit: `swap.equivalence` changes only the bicategorical owner through
`ObjectProperty.FullSubbicategory.equivalenceOfAmbient`. Its inverse, unit, counit, and
coherence are the data of `PseudoPullback.swap.equivalence`; the generic
`equivalenceOfAmbient.*` API exposes them. -/

end TwoFibreProduct

end CategoryTheory
