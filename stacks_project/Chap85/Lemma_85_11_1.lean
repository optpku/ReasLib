/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Flat
public import ReasLib.CategoryTheory.Sites.Grothendieck.Fiberwise

/-!
# Lemma 85.11.1

A morphism from a ringed simplicial total site is flat if and only if every
canonical component is flat, for both total-site presentations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite

universe u v w uD vD

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsSiteDiagram C J] 

variable [UnivLE.{max u v, w}]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

/- Lemma 85.11.1. Flatness is equivalent to flatness of all degree components
for the continuous-diagram total site. -/

end CategoryTheory.SimplicialSites

section Fiberwise

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [Grothendieck.IsFiberwiseSite F J]
variable (O : Sheaf (Grothendieck.precoverage F J).toGrothendieck RingCat.{w})

variable [UnivLE.{max u v, w}]

variable [GrothendieckTopology.HasSheafCompose
    (Grothendieck.precoverage F J).toGrothendieck (forget RingCat.{w})]
variable [∀ n : SimplexCategory,
    (Grothendieck.ι F (op n)).IsContinuous (J (op n)).toGrothendieck
      (Grothendieck.precoverage F J).toGrothendieck]
variable [∀ n : SimplexCategory,
    (Grothendieck.ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck
      (Grothendieck.precoverage F J).toGrothendieck]
variable [∀ n : SimplexCategory,
    ((J (op n)).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [∀ n : SimplexCategory, HasSheafify (J (op n)).toGrothendieck (Type w)]
variable [∀ n : SimplexCategory, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    (Grothendieck.ι F (op n)).op.HasPointwiseRightKanExtension P]

/- Lemma 85.11.1. Flatness is equivalent to flatness of all degree components
for the fiberwise Grothendieck total site. -/

end Fiberwise
