/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.EtaleBaseChange
import StacksCheckRecall

/-! Étale base change of direct images, higher direct images, and inverse images. -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable (h_cart : IsPullback h f' f g) [AlgebraicSpace.Etale g]

open AlgebraicGeometry.AlgebraicSpace

-- Local instance justification (proof-local temporary data): the certificate in each checked
-- result type is uniquely determined by the pullback square and the étale bottom edge.

/- Lemma 66.18.12: restriction along an étale base change commutes with direct image. -/

/- Higher direct images of abelian sheaves commute with the same restriction in every degree. -/

/- The inverse-image compatibility asserted in the footnote. -/

