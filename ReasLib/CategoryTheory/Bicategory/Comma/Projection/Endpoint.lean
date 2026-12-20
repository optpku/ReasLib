/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Basic.Computation

@[expose] public section

/-!
# Endpoint projections of colax comma bicategories

This leaf owns the two canonical endpoint pseudofunctors of a colax comma
bicategory and their computation API.
-/

universe wA vA uA wB vB uB wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace ColaxComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

section ProjectionImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Implementation boundary: raw projection functor assembly and its coherence live here. Public
users consume fst and the semantic computation facade below. -/

/-- The underlying prelax functor of the left comma projection. -/
private def fstPrelax : PrelaxFunctor (ColaxComma F G) A where
  obj := fun S ↦ S.left
  map := fun f ↦ f.left
  map₂ := fun η ↦ η.left
  map₂_id := id₂_left
  map₂_comp := comp₂_left

/-- The identity comparison for the left comma projection. -/
private def fstMapId (S : ColaxComma F G) :
    fstPrelax.map (𝟙 S) ≅ 𝟙 S.left :=
  Iso.refl _

/-- The composition comparison for the left comma projection. -/
private def fstMapComp {S T U : ColaxComma F G} (f : S ⟶ T) (g : T ⟶ U) :
    fstPrelax.map (f ≫ g) ≅ f.left ≫ g.left :=
  Iso.refl _

/- Proof strategy: unfold `fstPrelax`, `fstMapComp`, and comma left whiskering; reduce to
identity-isomorphism cancellation in the left endpoint hom-category. -/

/- Proof strategy: unfold the left projection and comma right whiskering; the equation reduces to
cancellation of the trivial composition comparisons. -/

/- Proof strategy: unfold the left projection data; its image of the comma associator is the
ambient left-endpoint associator, with identity comparison cells cancelling. -/

/- Proof strategy: unfold the left projection, comma left unitor, and identity comparisons; reduce
to the ambient left-unitor equation. -/

/- Proof strategy: unfold the left projection, comma right unitor, and identity comparisons; reduce
to the ambient right-unitor equation. -/

end Implementation

/- Proof strategy: unfold fst and project the object field of its private prelax core. -/

/- Proof strategy: unfold fst and project the map field of its private prelax core. -/

/- Proof strategy: unfold fst and project the 2-morphism map of its private prelax core. -/

/- Proof strategy: unfold fst and read the private identity comparison. -/

/- Proof strategy: unfold fst and read the private composition comparison. -/

namespace Implementation

/- Implementation boundary: raw right-projection assembly and coherence stay private; snd and its
semantic computation facade are the public surface. -/

/-- The underlying prelax functor of the right comma projection. -/
private def sndPrelax : PrelaxFunctor (ColaxComma F G) B where
  obj := fun S ↦ S.right
  map := fun f ↦ f.right
  map₂ := fun η ↦ η.right
  map₂_id := id₂_right
  map₂_comp := comp₂_right

/-- The identity comparison for the right comma projection. -/
private def sndMapId (S : ColaxComma F G) :
    sndPrelax.map (𝟙 S) ≅ 𝟙 S.right :=
  Iso.refl _

/-- The composition comparison for the right comma projection. -/
private def sndMapComp {S T U : ColaxComma F G} (f : S ⟶ T) (g : T ⟶ U) :
    sndPrelax.map (f ≫ g) ≅ f.right ≫ g.right :=
  Iso.refl _

/- Proof strategy: unfold the right projection and comma left whiskering; cancel its trivial
composition comparisons in the right endpoint hom-category. -/

/- Proof strategy: unfold `sndPrelax`, `sndMapComp`, and comma right whiskering; reduce to
identity-isomorphism cancellation at the right endpoint. -/

/- Proof strategy: unfold the right projection data; its image of the comma associator is the
ambient right-endpoint associator, with identity comparisons cancelling. -/

/- Proof strategy: unfold the right projection, comma left unitor, and identity comparisons; reduce
to the ambient left-unitor equation. -/

/- Proof strategy: unfold the right projection, comma right unitor, and identity comparisons;
reduce to the ambient right-unitor equation. -/

end Implementation

/- Proof strategy: unfold snd and project the object field of its private prelax core. -/

/- Proof strategy: unfold snd and project the map field of its private prelax core. -/

/- Proof strategy: unfold snd and project the 2-morphism map of its private prelax core. -/

/- Proof strategy: unfold snd and read the private identity comparison. -/

/- Proof strategy: unfold snd and read the private composition comparison. -/

end ProjectionImplementation

end ColaxComma
end Bicategory
end CategoryTheory
