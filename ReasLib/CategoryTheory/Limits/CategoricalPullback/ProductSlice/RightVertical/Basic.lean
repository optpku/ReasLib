/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-!
# Product-slice right-vertical functor

This file owns the base comparison and the induced functor from a product slice to a
categorical self-pullback. Observable formulas are kept in `RightVertical.Computations`.
-/

@[expose] public section

universe vC vXS uC uXS

namespace CategoryTheory

open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace Limits.CategoricalPullback.ProductSlice

section RightVertical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type uC} [Category.{vC} C] [Limits.HasBinaryProducts C]
variable {XS : Type uXS} [Category.{vXS} XS]
variable {U V : C} {gU : Over U ⥤ XS} {gV : Over V ⥤ XS} {xp : XS ⥤ C}

namespace RightVertical.Implementation

/- Proof strategy: compose the naturality equations for `eU.hom` and `eV.inv`, then reassociate
composition. -/

end RightVertical.Implementation

namespace RightVertical.Implementation

/-- The object of `xp ⊡ xp` determined by the two product-slice legs. -/
private noncomputable def object
    (eH : ((Over.map (Limits.prod.fst : Limits.prod U V ⟶ U) ⋙ gU) ⋙ xp) ≅
      ((Over.map (Limits.prod.snd : Limits.prod U V ⟶ V) ⋙ gV) ⋙ xp))
    (c : Over (Limits.prod U V)) : xp ⊡ xp where
  fst := gU.obj ((Over.map Limits.prod.fst).obj c)
  snd := gV.obj ((Over.map Limits.prod.snd).obj c)
  iso := eH.app c

/- Proof strategy: this is `eH.hom.naturality f` after unfolding the two composite functors. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and use the identity laws of
`Over.map`, `gU`, and `gV`. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and use the composition laws of
`Over.map`, `gU`, and `gV`. -/

end RightVertical.Implementation

end RightVertical

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
