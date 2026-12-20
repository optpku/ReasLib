/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Point evaluation of pseudofunctors

The strict pseudofunctor obtained by evaluating pseudofunctors and strong
transformations at one fixed source object. Computation rules live in
`Evaluation.At.Computations`.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Evaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The object part of evaluation at a fixed object of the source bicategory. -/
private def evaluationAtObj (a : B) (F : Pseudofunctor B D) : D :=
  F.obj a

/-- The 1-morphism part of evaluation at a fixed object of the source bicategory. -/
private def evaluationAtMap
    (a : B) {F G : Pseudofunctor B D} (η : F ⟶ G) :
    evaluationAtObj a F ⟶ evaluationAtObj a G :=
  η.app a

/-- The 2-morphism part of evaluation at a fixed object of the source bicategory. -/
private def evaluationAtMap₂
    (a : B) {F G : Pseudofunctor B D} {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    evaluationAtMap a η ⟶ evaluationAtMap a θ :=
  Γ.as.app a

/-- The identity comparison used by evaluation at a fixed object. -/
private def evaluationAtMapId (a : B) (F : Pseudofunctor B D) :
    evaluationAtMap a (𝟙 F) ≅ 𝟙 (evaluationAtObj a F) :=
  Iso.refl _

/-- The composition comparison used by evaluation at a fixed object. -/
private def evaluationAtMapComp
    (a : B) {F G H : Pseudofunctor B D} (η : F ⟶ G) (θ : G ⟶ H) :
    evaluationAtMap a (η ≫ θ) ≅ evaluationAtMap a η ≫ evaluationAtMap a θ :=
  Iso.refl _

end Evaluation

end Pseudofunctor

end CategoryTheory
