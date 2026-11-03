/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.TwoStage
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

variable {S T X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ T) (q : T ⟶ S)
variable [IsLocallyNoetherian S] [LocallyOfFiniteType pX]
variable [LocallyOfFiniteType pY] [LocallyOfFiniteType q]
variable (s : S) (t : T) (x : X) (y : Y)
variable (hx : pX x = s) (hy : pY y = t) (ht : q t = s)
variable [IsGRing (S.presheaf.stalk s)]
variable (σ : T.presheaf.stalk t →+*
  AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s))
variable [IsLocalHom σ]
variable (hσ_over :
  σ.comp (ht ▸ (q.stalkMap t).hom) =
    algebraMap (S.presheaf.stalk s)
      (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)))

/- Lemma 37.39.4: two compatible local algebra maps into completed stalks can, to every
positive order, be realized by two successive elementary étale neighbourhoods.  The comparison
between the two truncated base changes is recorded as a ring equivalence, together with its
compatibility with the maps from `Y` and from the completed base. -/

end AlgebraicGeometry.ArtinApproximation
