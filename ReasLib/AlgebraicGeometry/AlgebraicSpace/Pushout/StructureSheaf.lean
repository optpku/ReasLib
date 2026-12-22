/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeEmbedding
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square

/-!
# Structure sheaves of pushouts along thickenings

On the identified small étale sites of a thickening `Y ⟶ Y' = Y ⨿_X X'`, the structure
sheaf of `Y'` is the fibre product of `𝒪_Y` and `f'_* 𝒪_{X'}` over `f_* 𝒪_X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening

variable {S : Scheme.{u}}

/-- The two presentations of `V ×_{Y'} X` obtained by iterating fibre products along
`g` then `f`, and along `i'` then `i`, are isomorphic as algebraic spaces, using
`sq.w` to identify the cospans. -/
noncomputable def doublePullbackIso {X X' Y Y' : AlgebraicSpace S}
    {i : X ⟶ X'} {f : X ⟶ Y} {i' : X' ⟶ Y'} {g : Y ⟶ Y'}
    (sq : CommSq i f i' g) {V : smallEtaleSite Y'} {VY : smallEtaleSite Y}
    {VX' : smallEtaleSite X'} {VX_Y VX_X' : smallEtaleSite X}
    {mapY : VY.left ⟶ V.left} {mapX' : VX'.left ⟶ V.left}
    {mapXY : VX_Y.left ⟶ VY.left} {mapXX' : VX_X'.left ⟶ VX'.left}
    (hY : IsPullback VY.hom (ofOverMap mapY) g V.hom)
    (hX' : IsPullback VX'.hom (ofOverMap mapX') i' V.hom)
    (hXY : IsPullback VX_Y.hom (ofOverMap mapXY) f VY.hom)
    (hXX' : IsPullback VX_X'.hom (ofOverMap mapXX') i VX'.hom) :
    ofOver VX_Y.left ≅ ofOver VX_X'.left :=
  let hYpath : IsPullback VX_Y.hom (ofOverMap mapXY ≫ ofOverMap mapY) (f ≫ g) V.hom :=
    IsPullback.paste_vert hXY hY
  let hXpath : IsPullback VX_X'.hom (ofOverMap mapXX' ≫ ofOverMap mapX') (i ≫ i') V.hom :=
    IsPullback.paste_vert hXX' hX'
  let hXpath' : IsPullback VX_X'.hom (ofOverMap mapXX' ≫ ofOverMap mapX') (f ≫ g) V.hom :=
    @Eq.subst (X ⟶ Y')
      (fun p ↦ IsPullback VX_X'.hom (ofOverMap mapXX' ≫ ofOverMap mapX') p V.hom)
      (i ≫ i') (f ≫ g) sq.w hXpath
  hYpath.isoIsPullback _ _ hXpath'

namespace IsStructureSheafPullback

end IsStructureSheafPullback

end AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening
