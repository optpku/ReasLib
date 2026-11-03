/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.Pullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.Pushforward
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
import StacksCheckRecall

/-!
# 2-morphisms of categories fibred in groupoids act on presheaves

A 2-morphism `t : f ⟶ g` of categories fibred in groupoids over `(Sch/S)_fppf`
induces canonical isomorphisms `t^p : g^p ≅ f^p` and `_p t : _p f ≅ _p g`,
compatible with adjointness and with vertical and horizontal composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Opposite
open FiberedCategoryOver.Groupoids (toFunctor toNatTrans)
open scoped Bicategory

noncomputable section

universe u w

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/- Lemma 96.3.3 (1): a 2-morphism `t : f ⟶ g` of categories fibred in groupoids
over `(Sch/S)_fppf` induces a canonical isomorphism `t^p : g^p ≅ f^p` of
presheaf pullbacks. -/
@[stacks 06TM] #check (CategoryTheory.FiberedCategoryOver.Groupoids.presheafInverseImageIso :
  ∀ {X Y : GroupoidsOver S} {f g : X ⟶ Y} (t : f ⟶ g),
    presheafInverseImage (toFunctor g) (Type w) ≅
      presheafInverseImage (toFunctor f) (Type w))

/- On a presheaf `𝒢`, the components of `t^p` are `𝒢.map ((toNatTrans t).app x).op`. -/

/- Lemma 96.3.3 (2): the same 2-morphism induces a canonical isomorphism
`_p t : _p f ≅ _p g` of presheaf pushforwards. -/
@[stacks 06TM] #check (CategoryTheory.FiberedCategoryOver.Groupoids.presheafRanIso :
  ∀ {X Y : GroupoidsOver S} {f g : X ⟶ Y} (t : f ⟶ g)
    [∀ F : X.totalᵒᵖ ⥤ Type w, HasRightKanExtension (toFunctor f).op F]
    [∀ F : X.totalᵒᵖ ⥤ Type w, HasRightKanExtension (toFunctor g).op F],
    ((toFunctor f).op.ran : (X.totalᵒᵖ ⥤ Type w) ⥤ (Y.totalᵒᵖ ⥤ Type w)) ≅
      ((toFunctor g).op.ran : (X.totalᵒᵖ ⥤ Type w) ⥤ (Y.totalᵒᵖ ⥤ Type w)))

/- Lemma 96.3.3 (3): `t^p` and `_p t` are compatible with adjointness of
`(f^p ⊣ _p f)` and `(g^p ⊣ _p g)`. -/

/- Lemma 96.3.3 (4): `t^p` is compatible with vertical composition of
2-morphisms. -/

/- Lemma 96.3.3 (5): `_p t` is compatible with vertical composition of
2-morphisms. -/

/- Lemma 96.3.3 (6): `t^p` is compatible with left Bicategory whiskering of
2-morphisms. -/

/- Lemma 96.3.3 (7): `t^p` is compatible with right Bicategory whiskering of
2-morphisms. -/

/- Lemma 96.3.3 (8): `_p t` is compatible with left Bicategory whiskering of
2-morphisms. -/

/- Lemma 96.3.3 (9): `_p t` is compatible with right Bicategory whiskering of
2-morphisms. -/

end AlgebraicGeometry

end
