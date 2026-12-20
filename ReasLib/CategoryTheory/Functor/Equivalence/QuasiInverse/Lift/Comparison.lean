/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Basic

/-!
# Comparison API for quasi-inverse lifts

The comparison is built from one adjointified equivalence so its unit and counit satisfy the
triangle identities required by the universal property.
-/

@[expose] public section

universe vA uA vB uB vE uE

namespace CategoryTheory.Functor.QuasiInverse.liftFunctor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {E : Type uE} [Category.{vE} E]
variable {F : A ⥤ B}

/-- The counit of postcomposition by an adjointified equivalence, expressed as a natural
isomorphism on the whole functor category. Its component at `G` is the canonical comparison for
the lift of `G`. -/
def comparisonNatIso (e : QuasiInverse F) (E : Type uE) [Category.{vE} E] :
    e.liftFunctor E ⋙
        (Functor.whiskeringRight E A B).obj F ≅
      𝟭 (E ⥤ B) :=
  (e.adjointifyUnit.congrRight (E := E)).counitIso

/-- A comparison after applying the forward functor identifies a functor with the corresponding
lift through an explicit quasi-inverse. The quasi-inverse unit is adjointified so that this
comparison is coherent with the supplied counit. -/
def isoOfComparison (e : QuasiInverse F) (L : E ⥤ A) (G : E ⥤ B)
    (α : L ⋙ F ≅ G) :
    L ≅ (e.liftFunctor E).obj G :=
  Iso.isoCompInverse (H := e.adjointifyUnit) α

/-- Applying the original functor after a quasi-inverse lift recovers the input functor through
the supplied counit. -/
def comparisonIso (e : QuasiInverse F) (G : E ⥤ B) :
    (e.liftFunctor E).obj G ⋙ F ≅ G :=
  (comparisonNatIso e E).app G

/- Axiom audit: both isomorphisms are constructed by mathlib from `adjointifyUnit`; their
non-Prop data do not depend on `sorryAx`. -/

end CategoryTheory.Functor.QuasiInverse.liftFunctor
