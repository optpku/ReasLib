/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero.Evaluation
public import ReasLib.Algebra.Category.ModuleCat.LinearLift.NatTrans

/-!
# Natural transformations on square-zero evaluations

Natural transformations between functors with singleton evaluation at the base
ring and bijective square-zero product comparisons act linearly on the canonical
module structures of their square-zero evaluations.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TrivSqZeroExt

universe u

namespace CategoryTheory.Functor

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable {P : ObjectProperty (Over (CommAlgCat.of S R))}
variable [P.IsClosedUnderIsomorphisms] [P.ContainsFGTrivSqZeroExt]
variable {F G : P.FullSubcategory ⥤ Type u}

end CategoryTheory.Functor
