/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Basic.Bicategory
public import ReasLib.CategoryTheory.Bicategory.Comma.Projection.Endpoint

@[expose] public section

/-!
# Mapping colax comma bicategories

This leaf owns postcomposition of the two-sided colax comma construction by a
pseudofunctor, together with object, map, cell, and coherence comparison computations.
-/

universe wA vA uA wB vB uB wC vC uC wD vD uD

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace ColaxComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

section MapImplementation

variable {D : Type uD} [Bicategory.{wD, vD} D]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Implementation boundary: applying a pseudofunctor to the structural arrow and comparison
cell is explicit below. Only compatibility and pseudofunctor coherence are proof-valued. -/

/-- Apply a pseudofunctor to the structural arrow of a colax comma object. -/
private def mapObj (H : C ⥤ᵖ D) (S : ColaxComma F G) :
    ColaxComma (F.comp H) (G.comp H) where
  left := S.left
  right := S.right
  hom := H.map S.hom

/-- Apply a pseudofunctor to a colax comma `1`-morphism, inserting its composition
comparisons on the two sides of the mapped structural cell. -/
private def mapHom (H : C ⥤ᵖ D) {S T : ColaxComma F G} (f : S ⟶ T) :
    mapObj H S ⟶ mapObj H T where
  left := f.left
  right := f.right
  cell :=
    (H.mapComp (F.map f.left) T.hom).inv ≫ H.map₂ f.cell ≫
      (H.mapComp S.hom (G.map f.right)).hom

/- Proof strategy: expand `mapHom`, use `η.w`, and apply pseudofunctoriality of `H.map₂`
through the two composition comparisons. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint components are identities. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint components preserve vertical
composition definitionally. -/

/-- The left-endpoint isomorphism used in the identity comparison of comma mapping. -/
private def mapIdLeftIso (H : C ⥤ᵖ D) (S : ColaxComma F G) :
    (mapHom H (𝟙 S)).left ≅
      ((𝟙 (mapObj H S)) : mapObj H S ⟶ mapObj H S).left :=
  Iso.refl _

/-- The right-endpoint isomorphism used in the identity comparison of comma mapping. -/
private def mapIdRightIso (H : C ⥤ᵖ D) (S : ColaxComma F G) :
    (mapHom H (𝟙 S)).right ≅
      ((𝟙 (mapObj H S)) : mapObj H S ⟶ mapObj H S).right :=
  Iso.refl _

/- Proof strategy: expand the comma identity and `mapHom`; the equation is the identity
coherence of `H` combined with naturality of its composition comparisons. -/

/-- The left-endpoint isomorphism used in the composition comparison of comma mapping. -/
private def mapCompLeftIso (H : C ⥤ᵖ D)
    {S T U : ColaxComma F G} (f : S ⟶ T) (g : T ⟶ U) :
    (mapHom H (f ≫ g)).left ≅ (mapHom H f ≫ mapHom H g).left :=
  Iso.refl _

/-- The right-endpoint isomorphism used in the composition comparison of comma mapping. -/
private def mapCompRightIso (H : C ⥤ᵖ D)
    {S T U : ColaxComma F G} (f : S ⟶ T) (g : T ⟶ U) :
    (mapHom H (f ≫ g)).right ≅ (mapHom H f ≫ mapHom H g).right :=
  Iso.refl _

/- Proof strategy: expand comma composition and `mapHom`, then use the composition coherence
of `H` and its compatibility with left and right whiskering. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint equations reduce to identity comparison
cancellation because comma mapping leaves endpoint cells unchanged. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint equations reduce to identity comparison
cancellation because comma mapping leaves endpoint cells unchanged. -/

/- Proof strategy: apply `Hom₂.ext`; the two endpoint equations are the ambient associator
coherence with identity comparison cells. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint equations are the ambient left-unitor
coherence after trivial endpoint comparisons are removed. -/

/- Proof strategy: apply `Hom₂.ext`; both endpoint equations are the ambient right-unitor
coherence after trivial endpoint comparisons are removed. -/

end Implementation

/- Proof strategy: unfold `map` and project the left field of `Implementation.mapObj`. -/

/- Proof strategy: unfold `map` and project the right field of `Implementation.mapObj`. -/

/- Proof strategy: unfold `map` and project the structural-arrow field of
`Implementation.mapObj`. -/

/- Proof strategy: unfold `map` and project the left field of `Implementation.mapHom`. -/

/- Proof strategy: unfold `map` and project the right field of `Implementation.mapHom`. -/

/- Proof strategy: unfold `map` and read the explicit cell field of
`Implementation.mapHom`. -/

/- Proof strategy: unfold `map` and `Implementation.map₂`, then apply `hom₂Mk`. -/

/- Proof strategy: unfold `map` and `Implementation.map₂`, then apply `hom₂Mk`. -/

/- Proof strategy: unfold `map`, `Implementation.mapId`, and `isoMk`; its left endpoint
isomorphism is reflexivity. -/

/- Proof strategy: unfold `map`, `Implementation.mapId`, and `isoMk`; its right endpoint
isomorphism is reflexivity. -/

/- Proof strategy: unfold `map`, `Implementation.mapId`, and `isoMk`; the inverse left
endpoint of a reflexivity isomorphism is the identity cell. -/

/- Proof strategy: unfold `map`, `Implementation.mapId`, and `isoMk`; the inverse right
endpoint of a reflexivity isomorphism is the identity cell. -/

/- Proof strategy: unfold `map`, `Implementation.mapComp`, and `isoMk`; its left endpoint
isomorphism is reflexivity. -/

/- Proof strategy: unfold `map`, `Implementation.mapComp`, and `isoMk`; its right endpoint
isomorphism is reflexivity. -/

/- Proof strategy: unfold `map`, `Implementation.mapComp`, and `isoMk`; the inverse left
endpoint of a reflexivity isomorphism is the identity cell. -/

/- Proof strategy: unfold `map`, `Implementation.mapComp`, and `isoMk`; the inverse right
endpoint of a reflexivity isomorphism is the identity cell. -/

/- Data audit (mathlib 4.32): `ColaxComma.map` stores its mapped structural arrows, comparison
cells, endpoint `2`-cells, and both directions of its identity and composition comparison
isomorphisms explicitly. Its `sorryAx` dependencies are confined to compatibility equations and
pseudofunctor coherence fields; no endpoint, structural arrow, comparison cell, or isomorphism
component is selected by a proof witness. -/

end MapImplementation

end ColaxComma
end Bicategory
end CategoryTheory
