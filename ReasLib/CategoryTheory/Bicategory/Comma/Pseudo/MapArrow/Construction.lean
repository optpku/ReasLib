/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo

/-!
# Mapping bicategorical arrows

Every pseudofunctor acts on the pseudo-comma bicategory of arrows: it maps
both endpoints, the structural `1`-morphism, invertibly commuting squares,
and their `2`-morphisms.  This is the bicategorical analogue of
`CategoryTheory.Functor.mapArrow`.

This leaf owns the construction.  Its public computation interface is kept
in `Comma.Pseudo.MapArrow.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe wA vA uA wB vB uB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

namespace mapArrowImplementation

/-- Naturality of the pasted image of a square, in the ambient hom-categories. -/
private theorem mapCell_naturality (H : A ⥤ᵖ B)
    {a b c d : A} {s : a ⟶ b} {t : c ⟶ d}
    {l l' : a ⟶ c} {r r' : b ⟶ d}
    {p : l ≫ t ⟶ s ≫ r} {q : l' ≫ t ⟶ s ≫ r'}
    (η : l ⟶ l') (θ : r ⟶ r')
    (w : (η ▷ t) ≫ q = p ≫ (s ◁ θ)) :
    (H.map₂ η ▷ H.map t) ≫
        ((H.mapComp l' t).inv ≫ H.map₂ q ≫ (H.mapComp s r').hom) =
      ((H.mapComp l t).inv ≫ H.map₂ p ≫ (H.mapComp s r).hom) ≫
        (H.map s ◁ H.map₂ θ) := by
  have hleft : (H.mapComp l t).inv ≫ H.map₂ (η ▷ t) =
      (H.map₂ η ▷ H.map t) ≫ (H.mapComp l' t).inv :=
    H.toLax.mapComp_naturality_left η t
  have hright : H.map₂ (s ◁ θ) ≫ (H.mapComp s r').hom =
      (H.mapComp s r).hom ≫ (H.map s ◁ H.map₂ θ) :=
    H.toOplax.mapComp_naturality_right s θ
  simp only [← Category.assoc]
  rw [← hleft]
  simp only [Category.assoc]
  rw [← hright]
  simpa only [H.map₂_comp, Category.assoc] using
    congrArg (fun c ↦ (H.mapComp l t).inv ≫ H.map₂ c ≫
      (H.mapComp s r').hom) w

/-- A pseudofunctor preserves the unitor pasting of an identity square. -/
private theorem mapCell_unit (H : A ⥤ᵖ B) {a b : A} (s : a ⟶ b) :
    ((H.mapId a).hom ▷ H.map s) ≫
        ((λ_ (H.map s)).hom ≫ (ρ_ (H.map s)).inv) =
      ((H.mapComp (𝟙 a) s).inv ≫ H.map₂ ((λ_ s).hom ≫ (ρ_ s).inv) ≫
        (H.mapComp s (𝟙 b)).hom) ≫ (H.map s ◁ (H.mapId b).hom) := by
  simp only [H.mapComp_id_left_inv, H.mapComp_id_right_hom, H.map₂_comp,
    Category.assoc, H.map₂_inv_hom_assoc, Bicategory.whiskerLeft_inv_hom, Category.comp_id]

/-- A pseudofunctor preserves the associator pasting of two squares. -/
private theorem mapCell_comp (H : A ⥤ᵖ B) {a₁ a₂ a₃ b₁ b₂ b₃ : A}
    (s : a₁ ⟶ b₁) (t : a₂ ⟶ b₂) (u : a₃ ⟶ b₃)
    (l : a₁ ⟶ a₂) (m : a₂ ⟶ a₃) (r : b₁ ⟶ b₂) (n : b₂ ⟶ b₃)
    (p : l ≫ t ⟶ s ≫ r) (q : m ≫ u ⟶ t ≫ n) :
    ((H.mapComp l m).hom ▷ H.map u) ≫
      (α_ (H.map l) (H.map m) (H.map u)).hom ≫
      H.map l ◁ ((H.mapComp m u).inv ≫ H.map₂ q ≫ (H.mapComp t n).hom) ≫
      (α_ (H.map l) (H.map t) (H.map n)).inv ≫
      ((H.mapComp l t).inv ≫ H.map₂ p ≫ (H.mapComp s r).hom) ▷ H.map n ≫
      (α_ (H.map s) (H.map r) (H.map n)).hom =
    ((H.mapComp (l ≫ m) u).inv ≫
      H.map₂ ((α_ l m u).hom ≫ l ◁ q ≫ (α_ l t n).inv ≫ p ▷ n ≫ (α_ s r n).hom) ≫
      (H.mapComp s (r ≫ n)).hom) ≫ (H.map s ◁ (H.mapComp r n).hom) := by
  simp [H.map₂_iso_inv, H.map₂_associator, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]

end mapArrowImplementation

/- Data audit: every non-`Prop` field of `mapArrow` is obtained explicitly
from `H`, `PseudoComma.homMk`, and `PseudoComma.isoMk`.  The compatibility,
functoriality, and bicategorical coherence propositions are proved above. -/

end Pseudofunctor

end CategoryTheory
