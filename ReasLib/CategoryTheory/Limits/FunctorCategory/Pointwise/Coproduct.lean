/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Limits.FunctorCategory.Pointwise.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise coproducts in functor categories

This file supplies fixed-family and binary coproduct instances in functor categories, together
with the stable comparison isomorphisms relating evaluation to the corresponding coproducts of
values.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v v' u u'

namespace CategoryTheory.Limits.FunctorCategory

variable {K : Type u} [Category.{v} K]
variable {C : Type u'} [Category.{v'} C]

section Coproduct

variable {T : Type w} (F : T → K ⥤ C)

/-- `HasPointwiseCoproduct F` records only the coproducts of the particular evaluated families
`fun t ↦ (F t).obj k`. It is the fixed-diagram alternative to requiring every `T`-indexed
coproduct in `C`. -/
@[stacks 016W "pointwise existence of a coproduct of functors"]
class HasPointwiseCoproduct : Prop where
  /-- Every evaluated family has its required coproduct. -/
  hasCoproduct (k : K) : HasCoproduct (fun t ↦ (F t).obj k)

attribute [instance] HasPointwiseCoproduct.hasCoproduct

namespace HasPointwiseCoproduct

end HasPointwiseCoproduct

/-- A pointwise coproduct supplies the coproduct in the exact form requested by an evaluation
functor. -/
@[stacks 016W "evaluated family coproduct"]
instance (priority := low) pointwise.sigma.hasCoproduct [HasPointwiseCoproduct F] (k : K) :
    HasCoproduct (fun t ↦ ((evaluation K C).obj k).obj (F t)) :=
  (inferInstance : HasPointwiseCoproduct F).hasCoproduct k

/-- A pointwise coproduct hypothesis supplies the evaluated discrete colimit used to construct
the coproduct in the functor category. -/
@[stacks 016W "evaluated coproduct diagram"]
noncomputable instance (priority := low) pointwise.sigma.hasColimit
    [HasPointwiseCoproduct F] (k : K) :
    HasColimit ((Discrete.functor F).flip.obj k) :=
  hasColimit_of_iso
    (Discrete.natIso (fun t ↦ Iso.refl ((F t.as).obj k)) :
      Discrete.functor (fun t ↦ (F t).obj k) ≅
        (Discrete.functor F).flip.obj k).symm

/-- Objectwise coproducts give the canonical coproduct of a fixed family of functors. -/
@[stacks 016W "pointwise coproduct of functors"]
public noncomputable abbrev pointwise.coproduct (F : T → K ⥤ C)
    [HasPointwiseCoproduct F] :
    HasCoproduct F :=
  functorCategoryHasColimit (Discrete.functor F)

/-- Evaluation identifies a coproduct of a fixed family of functors with the corresponding
coproduct of its values, without assuming that the target category has every coproduct of this
shape. -/
@[stacks 016W "evaluation of a pointwise coproduct"]
noncomputable def evaluation.sigmaIso [HasPointwiseCoproduct F] (k : K) :
    (∐ F).obj k ≅ ∐ fun t ↦ (F t).obj k :=
  evaluation.colimitIso (Discrete.functor F) k ≪≫
    HasColimit.isoOfNatIso
      (Discrete.compNatIsoDiscrete F ((evaluation K C).obj k))

end Coproduct

section BinaryCoproduct

variable (X Y : K ⥤ C)

namespace Binary

/-- `Binary.HasPointwiseCoproduct X Y` records binary coproducts of `X.obj k` and `Y.obj k` at
every object `k`, without requiring unrelated binary coproducts in `C`. -/
@[stacks 016W "pointwise existence of a binary coproduct of functors"]
class HasPointwiseCoproduct : Prop where
  /-- Every pair of evaluated objects has its required binary coproduct. -/
  hasBinaryCoproduct (k : K) : HasBinaryCoproduct (X.obj k) (Y.obj k)

attribute [instance] HasPointwiseCoproduct.hasBinaryCoproduct

namespace HasPointwiseCoproduct

end HasPointwiseCoproduct

end Binary

/-- A pointwise binary coproduct supplies the binary coproduct in the exact form requested by an
evaluation functor. -/
@[stacks 016W "evaluated pair coproduct"]
instance (priority := low) pointwise.pair.hasBinaryCoproduct
    [Binary.HasPointwiseCoproduct X Y] (k : K) :
    HasBinaryCoproduct (((evaluation K C).obj k).obj X)
      (((evaluation K C).obj k).obj Y) :=
  (inferInstance : Binary.HasPointwiseCoproduct X Y).hasBinaryCoproduct k

/-- The evaluated pair diagram has a colimit whenever its two values have a binary coproduct. -/
@[stacks 016W "objectwise pair colimit"]
noncomputable instance (priority := low) pointwise.pair.hasColimit
    [Binary.HasPointwiseCoproduct X Y] (k : K) :
    HasColimit ((pair X Y).flip.obj k) :=
  hasColimit_of_iso (pairComp X Y ((evaluation K C).obj k))

/-- Objectwise binary coproducts give the canonical binary coproduct in a functor category. -/
@[stacks 016W "objectwise binary coproduct"]
public noncomputable abbrev pointwise.binaryCoproduct (F G : K ⥤ C)
    [Binary.HasPointwiseCoproduct F G] :
    HasBinaryCoproduct F G :=
  functorCategoryHasColimit (pair F G)

/-- Evaluation identifies a functor-category binary coproduct with the corresponding objectwise
coproduct. -/
@[stacks 016W]
noncomputable def evaluation.coproductIso
    [Binary.HasPointwiseCoproduct X Y] (k : K) :
    (X ⨿ Y).obj k ≅ X.obj k ⨿ Y.obj k :=
  evaluation.colimitIso (pair X Y) k ≪≫
    HasColimit.isoOfNatIso (pairComp X Y ((evaluation K C).obj k))

end BinaryCoproduct

end CategoryTheory.Limits.FunctorCategory
