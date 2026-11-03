/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Coherence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Full-subbicategory two-fibre-product pseudofunctor

The ambient composite and its canonical lift through an object property closed under the
selected pseudo-pullback.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

/- Data audit: `pseudofunctor` is a generic full-subbicategory lift of the explicit
`BasedCategory.PseudoPullback.pseudofunctor`. Its non-`Prop` fields come from the componentwise
cospan map and the ambient explicit pseudo-pullback; the closure class supplies only membership
proofs. -/

end TwoFibreProduct

end CategoryTheory
