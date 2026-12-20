/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Transferring a square across equivalences

Given equivalences `E : A ≌ B` and `F : C ≌ D`, functors `K : A ⥤ C` and `H : B ⥤ D`,
and a natural isomorphism `K ⋙ F.functor ≅ E.functor ⋙ H`, `transferSquare` constructs
a natural isomorphism `H ⋙ F.inverse ≅ E.inverse ⋙ K`. It uses the inverse of the counit
of `E` to insert `E.inverse ⋙ E.functor` on the left, then uses the given square in reverse
and the inverse of the unit of `F` to cancel `F.functor ⋙ F.inverse` on the right.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace CategoryTheory.Equivalence

/-- Transfer a commuting square across specified equivalences, using their unit and counit. -/
def transferSquare.{uA, uB, uC, uD} {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
    [Category A] [Category B] [Category C] [Category D]
    (E : A ≌ B) (F : C ≌ D) (H : B ⥤ D) (K : A ⥤ C)
    (e : K ⋙ F.functor ≅ E.functor ⋙ H) :
    H ⋙ F.inverse ≅ E.inverse ⋙ K :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight E.counitIso.symm (H ⋙ F.inverse) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E.inverse
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.symm F.inverse ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft K F.unitIso.symm ≪≫ Functor.rightUnitor K)

end CategoryTheory.Equivalence

