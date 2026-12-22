/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import
  ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Components

/-!
# Unit coherence for pseudofunctor composition

This leaf provides the left and right unit equivalences for composition of
pseudofunctors.  As with associativity, the object, `1`-morphism, and
`2`-morphism actions agree definitionally, but the pseudofunctor comparison
cells are retained through explicit strong transformations.
-/

@[expose] public section

universe wB vB uB wC vC uC

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The naturality isomorphism for the left unit comparison of a pseudofunctor. -/
private def idCompStrongTransNaturality
    (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    ((Pseudofunctor.id B).comp F).map f ≫ 𝟙 (F.obj b) ≅
      𝟙 (((Pseudofunctor.id B).comp F).obj a) ≫ F.map f :=
  (ρ_ (((Pseudofunctor.id B).comp F).map f)) ≪≫ (λ_ (F.map f)).symm

namespace idComp

end idComp

/-- The naturality isomorphism for the right unit comparison of a pseudofunctor. -/
private def compIdStrongTransNaturality
    (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    (F.comp (Pseudofunctor.id C)).map f ≫ 𝟙 (F.obj b) ≅
      𝟙 ((F.comp (Pseudofunctor.id C)).obj a) ≫ F.map f :=
  (ρ_ ((F.comp (Pseudofunctor.id C)).map f)) ≪≫ (λ_ (F.map f)).symm

namespace compId

end compId

end Pseudofunctor

end CategoryTheory
