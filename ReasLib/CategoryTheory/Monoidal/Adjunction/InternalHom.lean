/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom across a monoidal adjunction

@stack 0E1W

For a monoidal adjunction `L ⊣ R`, the two functors
`R ⋙ Hom_C(K, -)` and `Hom_D(L K, -) ⋙ R` are right adjoint to naturally
isomorphic fixed-left tensor functors.  This file packages the resulting
relative internal-Hom comparison without choosing a new internal-Hom object.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.Adjunction.InternalHom

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {L : C ⥤ D} {R : D ⥤ C}

/-- The composite adjunction with right adjoint `R ⋙ Hom_C(K, -)`. -/
@[stacks 0E1W "source relative internal-Hom adjunction"]
noncomputable def sourceAdjunction (adj : L ⊣ R) (H : MonoidalClosed C) (K : C) :
    tensorLeft K ⋙ L ⊣ R ⋙ MonoidalClosed.ihomOf H K :=
  (MonoidalClosed.adjunctionOf H K).comp adj

/-- The composite adjunction with right adjoint `Hom_D(L K, -) ⋙ R`. -/
@[stacks 0E1W "target relative internal-Hom adjunction"]
noncomputable def targetAdjunction (adj : L ⊣ R) (H : MonoidalClosed D) (K : C) :
    L ⋙ tensorLeft (L.obj K) ⊣ MonoidalClosed.ihomOf H (L.obj K) ⋙ R :=
  adj.comp (MonoidalClosed.adjunctionOf H (L.obj K))

end CategoryTheory.Adjunction.InternalHom
