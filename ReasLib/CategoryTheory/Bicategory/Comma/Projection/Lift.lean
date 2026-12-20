/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import ReasLib.CategoryTheory.Bicategory.Comma.Projection.Endpoint

@[expose] public section

/-!
# Lifts into colax comma bicategories

This leaf owns the canonical pseudofunctor induced by an oplax square, together
with its object, morphism, and projection computation API.
-/

universe wA vA uA wB vB uB wC vC uC wD vD uD

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {D : Type uD} [Bicategory.{wD, vD} D]

namespace ColaxComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

section LiftImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The object of a colax comma bicategory induced by two pseudofunctors and an
oplax comparison between their composites. -/
def liftObj (P : D ⥤ᵖ A) (Q : D ⥤ᵖ B)
    (α : Lax.OplaxTrans ((P.comp F).toLax) ((Q.comp G).toLax))
    (d : D) : ColaxComma F G where
  left := P.obj d
  right := Q.obj d
  hom := α.app d

/-- The colax comma `1`-morphism induced by the naturality cell of an oplax
comparison. -/
def liftMap (P : D ⥤ᵖ A) (Q : D ⥤ᵖ B)
    (α : Lax.OplaxTrans ((P.comp F).toLax) ((Q.comp G).toLax))
    {d e : D} (f : d ⟶ e) : liftObj P Q α d ⟶ liftObj P Q α e where
  left := P.map f
  right := Q.map f
  cell := α.naturality f

/-- The comma `2`-morphism induced by naturality of an oplax comparison. -/
def liftMap₂ (P : D ⥤ᵖ A) (Q : D ⥤ᵖ B)
    (α : Lax.OplaxTrans ((P.comp F).toLax) ((Q.comp G).toLax))
    {d e : D} {f g : d ⟶ e} (η : f ⟶ g) :
    liftMap P Q α f ⟶ liftMap P Q α g where
  left := P.map₂ η
  right := Q.map₂ η
  w := α.naturality_naturality η

/- Proof strategy: apply comma `2`-morphism extensionality and use `P.map₂_id` and `Q.map₂_id`
on the endpoint components. -/

/- Proof strategy: apply comma `2`-morphism extensionality; the two endpoint equations are
`P.map₂_comp` and `Q.map₂_comp`. -/

namespace Implementation

/- Implementation boundary: the prelax packaging, comparison isomorphisms, and pseudofunctor
coherence are private. The public lift owner retains semantic obj, map, and map₂ facades. -/

/- Proof strategy: normalize the canonical comma identity cell and rewrite with `α.naturality_id`; cancel the
remaining factors using the identity coherences of `P`, `Q`, `F`, and `G`. -/

/- Proof strategy: normalize the canonical comma composite cell, use `α.naturality_comp` for the central pasting, and rewrite
the boundary with the composition coherences of `P`, `Q`, `F`, and `G`. -/

/- Proof strategy: apply comma `2`-morphism extensionality; the endpoint equations are the
left-whiskering coherence axioms of `P` and `Q`. -/

/- Proof strategy: apply comma `2`-morphism extensionality; use the right-whiskering coherence
axioms of `P` and `Q` on the endpoint components. -/

/- Proof strategy: apply comma `2`-morphism extensionality; the two endpoint equations are
precisely the associator coherence axioms of `P` and `Q`. -/

/- Proof strategy: apply comma `2`-morphism extensionality; reduce the endpoints to the left-unitor
coherence axioms of `P` and `Q`. -/

/- Proof strategy: apply comma `2`-morphism extensionality; reduce the endpoints to the
right-unitor coherence axioms of `P` and `Q`. -/

end Implementation

/- Proof strategy: unfold lift and project the object field of its private prelax core. -/

/- Proof strategy: unfold lift and project the map field of its private prelax core. -/

/- Proof strategy: unfold lift and project the 2-morphism map of its private prelax core. -/

/- Proof strategy: use pseudofunctor extensionality; object, map, and `2`-map projections of `lift`
are definitionally the corresponding fields of `P`. -/

/- Proof strategy: use pseudofunctor extensionality; the right endpoint projections of `lift` are
definitionally the object, map, and `2`-map data of `Q`. -/

end LiftImplementation

end ColaxComma
end Bicategory
end CategoryTheory
