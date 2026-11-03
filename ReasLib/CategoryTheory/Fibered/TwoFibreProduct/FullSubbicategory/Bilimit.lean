/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Bilimit

/-!
# Bilimit cone for explicit two-fibre products

The chosen pseudo-pullback cone and its bilimit certificate in a full subbicategory.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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

variable {X Y S : P.FullSubbicategory}

/- Proof strategy: identify `cone F G` with
`Bicategory.PseudoPullbackCone.inFull P
  (BasedCategory.PseudoPullback.cone F.hom G.hom) _`, then apply
`Bicategory.PseudoPullbackCone.inFull.isBilimit` and
`BasedCategory.PseudoPullback.cone.isBilimit`. -/

end TwoFibreProduct

end CategoryTheory
