/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.StructureSheaf

/-!
# The comparison span for pushouts along closed immersions

A pair of schemes over `X` and `Y` with identified pullbacks to `Z` determines a span
with the common pullback at its center. The definition `rightLeg` takes the center to
be the pullback from the `X` side. It uses the chosen identification to pass to the
pullback from the `Y` side and then projects to the scheme over `Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

variable {Z X Y : Scheme.{u}}

/-- The projection from the pullback of `P.fst.hom` along `i` to `P.snd.left`,
transported through the chosen isomorphism in `P`. -/
def rightLeg (i : Z ⟶ X) (j : Z ⟶ Y)
    (P : CategoricalPullback (Over.pullback i) (Over.pullback j)) :
    pullback P.fst.hom i ⟶ P.snd.left :=
  P.iso.hom.left ≫ pullback.fst P.snd.hom j

end AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
