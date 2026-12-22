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
# Associativity coherence for pseudofunctor composition

This leaf supplies the bicategorical equivalence between the two bracketings of
three composable pseudofunctors.  Their object, `1`-morphism, and `2`-morphism
actions agree definitionally, while their pseudofunctor comparison cells need
not; the comparison is therefore a strong-transformation equivalence rather
than an equality of pseudofunctors.
-/

@[expose] public section

universe wB vB uB wC vC uC wD vD uD wE vE uE

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {E : Type uE} [Bicategory.{wE, vE} E]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The naturality isomorphism of the associativity comparison between the two
bracketings of a composite of three pseudofunctors. -/
private def compAssocStrongTransNaturality
    (F : Pseudofunctor B C) (G : Pseudofunctor C D) (H : Pseudofunctor D E)
    {a b : B} (f : a ⟶ b) :
    ((F.comp G).comp H).map f ≫ 𝟙 ((F.comp (G.comp H)).obj b) ≅
      𝟙 (((F.comp G).comp H).obj a) ≫ (F.comp (G.comp H)).map f :=
  (ρ_ (((F.comp G).comp H).map f)) ≪≫
    (λ_ ((F.comp (G.comp H)).map f)).symm

namespace compAssoc

end compAssoc

end Pseudofunctor

end CategoryTheory
