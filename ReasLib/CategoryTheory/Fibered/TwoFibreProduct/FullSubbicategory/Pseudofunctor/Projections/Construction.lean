/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Projections.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection transformations for full-subbicategory two-fibre products

The canonical endpoint projections assembled as strong transformations.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

/- Data and axiom audit (mathlib 4.32):

`pseudofunctor.fst` and `pseudofunctor.snd` reuse the explicit selected projections and
comparison isomorphisms. Their non-`Prop` fields contain no new choice or placeholder data;
`sorryAx` is confined to Prop-valued strong-transformation coherence fields. -/

end TwoFibreProduct

end CategoryTheory
