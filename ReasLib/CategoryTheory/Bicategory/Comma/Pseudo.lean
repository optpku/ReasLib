/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import ReasLib.CategoryTheory.Bicategory.LocalProperties
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.LocalProperties
public import ReasLib.CategoryTheory.Bicategory.Comma.Projection.Endpoint

@[expose] public section

/-!
# Pseudo comma bicategories

This leaf selects the locally full bicategory of colax comma morphisms whose
comparison cells are invertible and exposes its projections and strong comparison.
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

/-- The hom property selecting colax comma `1`-morphisms whose comparison cell
is invertible. These are the tight morphisms of the comma enhancement. -/
def pseudoHomProperty (F : A ⥤ᵖ C) (G : B ⥤ᵖ C) :
    HomProperty (fun S : ColaxComma F G ↦ S) :=
  fun _ _ f ↦ IsIso f.cell

namespace pseudoHomProperty

/- Proof strategy: unfold `pseudoHomProperty` and use the public identity-cell computation; every factor is an isomorphism supplied
by a pseudofunctor comparison or bicategory unitor. -/

/- Proof strategy: unfold `pseudoHomProperty` and use the canonical composite-cell pasting; combine `hf` and `hg` with
isomorphism instances for map comparisons, associators, and whiskerings. -/

/- Proof strategy: transport the `IsIso` comparison-cell witness across the ambient hom-category
isomorphism and use the inverse isomorphism for the converse direction. -/

end pseudoHomProperty

end ColaxComma

namespace PseudoComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

section ComparisonImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Implementation boundary: strong-comparison coherence is private; the public comparison exposes
its component and generating naturality isomorphism through semantic simp lemmas. -/

/- Proof strategy: cancel the invertible structural cells in the ambient comma compatibility
equation, reversing the colax orientation into the displayed strong one. -/

/- Proof strategy: specialize ambient identity coherence and invert its selected comparison cell;
unit coherence gives the strong identity equation. -/

/- Proof strategy: invert the ambient composite pasting, use the two selected cell isomorphisms,
and normalize the reversed order by associator naturality. -/

end Implementation

/- Proof strategy: unfold comparison and read its app field. -/

/- Proof strategy: unfold comparison and read its strong naturality field. -/

end ComparisonImplementation

/- Proof strategy: local groupoidality of `C` makes every ambient comparison invertible, so every
colax morphism lifts canonically; `2`-morphisms are unchanged. -/

end PseudoComma

end Bicategory

end CategoryTheory
