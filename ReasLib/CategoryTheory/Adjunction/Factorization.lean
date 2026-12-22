/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Maps from a factorization of a left adjoint

Suppose `L ⊣ R` and `F ⊣ G`. A comparison `L ⟶ F ⋙ P` gives a map
`G.obj X ⟶ R.obj (P.obj X)` by transposing the image of the counit at `X`.
The two factors of a relative Künneth morphism use this construction with
different intermediate categories.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Adjunction

variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  {L : C ⥤ D} {R : D ⥤ C} {F : C ⥤ B} {G : B ⥤ C}

/-- Apply the comparison, then the image under `P` of the counit for `F ⊣ G`. -/
def counitOfFactorization (adjF : F ⊣ G) (P : B ⥤ D) (w : L ⟶ F ⋙ P) (X : B) :
    L.obj (G.obj X) ⟶ P.obj X :=
  w.app (G.obj X) ≫ P.map (adjF.counit.app X)

/-- Transpose the counit composite along `L ⊣ R`. -/
def rightMapOfFactorization (adj : L ⊣ R) (adjF : F ⊣ G) (P : B ⥤ D)
    (w : L ⟶ F ⋙ P) (X : B) : G.obj X ⟶ R.obj (P.obj X) :=
  adj.homEquiv _ _ (adjF.counitOfFactorization P w X)

end CategoryTheory.Adjunction
