/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.PresheafComposition
import StacksCheckRecall

/-!
# Functoriality of presheaf pullback and pushforward along 1-morphisms

For composable 1-morphisms of categories fibred in groupoids over `(Sch/S)_fppf`,
presheaf pullback is strictly functorial and presheaf pushforward is functorial
up to a canonical isomorphism compatible with adjunctions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

variable {S : Scheme.{u}} {X Y Z : GroupoidsOver S} (f : X ⟶ Y) (g : Y ⟶ Z)

/- Lemma 96.3.2. Presheaf pullback along a composite equals the composite of
pullbacks; pushforward has the canonical composition isomorphism below,
compatible with the individual and composite adjunctions. -/

#check (AlgebraicGeometry.presheafPushforwardCompIso f g :
  ((toFunctor (f ≫ g)).op.ran :
    (X.totalᵒᵖ ⥤ Type (u + 1)) ⥤ (Z.totalᵒᵖ ⥤ Type (u + 1))) ≅
    ((toFunctor f).op.ran ⋙ (toFunctor g).op.ran :
      (X.totalᵒᵖ ⥤ Type (u + 1)) ⥤ (Z.totalᵒᵖ ⥤ Type (u + 1))))

end
