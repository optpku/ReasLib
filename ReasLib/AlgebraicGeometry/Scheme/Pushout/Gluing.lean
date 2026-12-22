/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.CategoryTheory.Sites.Family.Overlap.Basic
import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.StructureSheaf
public import ReasLib.RingTheory.Pullback.Spectrum
public import ReasLib.RingTheory.Pullback.LocalizationAway

/-!
# Overlaps for gluing across a thickening

Let `X ⟶ X'` be a thickening and `X ⟶ Y` an affine morphism. A compatible
pair consists of schemes over `Y` and `X'` with an isomorphism between
their pullbacks to `X`. The chosen overlap is the pullback from the
`Y` side. This module defines its two projections, using the compatibility
isomorphism for the projection to the `X'` side, and the map on overlaps
induced by a morphism of compatible pairs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.Gluing

variable {X X' Y : Scheme.{u}}

/-- The overlap underlying a compatible pair is the selected pullback `P.fst.left ×_Y X`. -/
abbrev overlap (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) : Scheme.{u} :=
  ((Over.pullback f).obj P.fst).left

/-- The projection from the overlap to the scheme over `Y`. -/
abbrev toFst (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    overlap i f P ⟶ P.fst.left :=
  pullback.fst P.fst.hom f

/-- The projection from the overlap to the scheme over `X'`, transported through the structural
isomorphism of the compatible pair. -/
def toSnd (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    overlap i f P ⟶ P.snd.left :=
  P.iso.hom.left ≫ pullback.fst P.snd.hom i

/-- The map on overlaps induced by a morphism of compatible pairs. -/
abbrev overlapMap (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    overlap i f P ⟶ overlap i f Q :=
  ((Over.pullback f).map k.fst).left

end AlgebraicGeometry.Scheme.Pushout.Gluing
