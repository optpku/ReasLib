/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Choice

/-!
# Diagram lifting through explicit quasi-inverses

This file lifts a diagram of functors through an explicit quasi-inverse.  It owns the natural
comparison with the original diagram and the canonical independence of the quasi-inverse data.
-/

@[expose] public section

universe vA uA vB uB vE uE vK uK

namespace CategoryTheory.Functor.QuasiInverse.liftFunctor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {E : Type uE} [Category.{vE} E]
variable {K : Type uK} [Category.{vK} K]
variable {F : A ⥤ B}

/-- Lift every functor in a diagram through an explicitly supplied quasi-inverse. The source
category `E` is inferred from the codomain of `P`. -/
def diagram (e : QuasiInverse F) (P : K ⥤ (E ⥤ B)) : K ⥤ (E ⥤ A) :=
  P ⋙ e.liftFunctor E

namespace diagram

/-- The lifted diagram followed by the original functor is naturally isomorphic to the input
diagram. -/
def comparisonIso (e : QuasiInverse F) (P : K ⥤ (E ⥤ B)) :
    diagram e P ⋙ (Functor.whiskeringRight E A B).obj F ≅ P :=
  Functor.associator P (e.liftFunctor E)
      ((Functor.whiskeringRight E A B).obj F) ≪≫
    Functor.isoWhiskerLeft P (comparisonNatIso e E) ≪≫
    P.rightUnitor

/-- Changing the explicit quasi-inverse gives a canonical isomorphism between the lifted
diagrams. -/
def choiceIso (e e' : QuasiInverse F) (P : K ⥤ (E ⥤ B)) :
    diagram e P ≅ diagram e' P :=
  Functor.isoWhiskerLeft P (choiceNatIso e e' E)

/- Axiom audit: the lifted diagram and both isomorphisms are composites and whiskerings of
explicit functorial data. The statement-stage debt is confined to computation and coherence
theorems. -/

end diagram

end CategoryTheory.Functor.QuasiInverse.liftFunctor
