/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.DerivedPushforward
import StacksCheckRecall

/-!
# Lemma 61.17.2

Restriction of `Rf_big,*` to a small pro-étale site agrees with `Rf_small,*`
of the restriction, and the same comparison holds after cartesian base change
on both the small and the big sites.
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived.Over

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.17.2. Restriction of the big derived direct image to the small site. -/

/- The cartesian comparison after relocalization to the small site. -/

section BigBaseChange

variable {S T S' T' : Scheme.{u}}
variable (f : T ⟶ S) (g : S' ⟶ S) (f' : T' ⟶ S') (g' : T' ⟶ T)
variable (sq : IsPullback g' f' f g)
variable [HasSheafify (proetaleTopology.over S) AddCommGrpCat.{u + 1}]
variable [HasSheafify (proetaleTopology.over T) AddCommGrpCat.{u + 1}]
variable [HasSheafify (proetaleTopology.over S') AddCommGrpCat.{u + 1}]
variable [HasSheafify (proetaleTopology.over T') AddCommGrpCat.{u + 1}]
variable [∀ P : (Over T)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (Over.map f).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Over T')ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (Over.map f').op.HasPointwiseRightKanExtension P]

/- The canonical base-change transformation on the big sites is invertible. -/

/- Its isomorphism at every unbounded derived abelian sheaf. -/

end BigBaseChange

end AlgebraicGeometry.Scheme.ProEt
