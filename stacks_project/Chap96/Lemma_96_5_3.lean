/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.RepresentablePushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits Opposite
open FiberedCategoryOver.Groupoids AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

universe u w

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable (f : X ⟶ Y)  (τ : StandardTopology)

/- Lemma 96.5.3: the representing functor of a representable morphism defines a
morphism of associated sites, is continuous, and induces the same morphism of
topoi; presheaf pushforward is evaluation at the representing object. -/

section morphismOfTopoiIn

variable [HasSheafify (X.associatedTopology τ) (Type (max (u + 1) w))]

end morphismOfTopoiIn

variable [∀ P : X.totalᵒᵖ ⥤ Type w, HasRightKanExtension (toFunctor f).op P]
variable (F : X.totalᵒᵖ ⥤ Type w) (y : Y.total)

