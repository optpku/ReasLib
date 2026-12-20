/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.Topology.Sheaves.Pullback.Composition

/-!
# Sheaves on the big Zariski site as compatible local sheaves

A sheaf of types on the big Zariski site over a scheme can be described by a
sheaf on every scheme over the base, together with compatible inverse-image
maps which are isomorphisms along open immersions.
-/

@[expose] public section

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open scoped TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Zariski.Big

/-- A compatible family of sheaves on schemes over `S`, with transition maps in
the inverse-image direction. -/
structure SheafData (S : Scheme.{u}) where
  /-- The sheaf attached to a scheme over `S`. -/
  obj : ∀ T : Over S, TopCat.Sheaf (Type u) T.left.toTopCat
  /-- The inverse-image map attached to a morphism of schemes over `S`. -/
  pullbackMap : ∀ {T' T : Over S} (f : T' ⟶ T),
    (TopCat.Sheaf.pullback (Type u) f.left.base).obj (obj T) ⟶ obj T'
  /-- Transition maps agree with composition through the canonical comparison
  between iterated and composite inverse image. -/
  comp : ∀ {T'' T' T : Over S} (g : T'' ⟶ T') (f : T' ⟶ T),
    (TopCat.Sheaf.pullbackComp g.left.base f.left.base).hom.app (obj T) ≫
        pullbackMap (g ≫ f) =
      (TopCat.Sheaf.pullback (Type u) g.left.base).map (pullbackMap f) ≫
        pullbackMap g
  /-- A transition map along an open immersion is an isomorphism. -/
  isIso_of_isOpenImmersion : ∀ {T' T : Over S} (f : T' ⟶ T)
    [IsOpenImmersion f.left], IsIso (pullbackMap f)

namespace SheafData

variable {S : Scheme.{u}}

/-- The object of the big Zariski slice represented by an open subset of a
scheme over `S`. -/
abbrev openOver (T : Over S) (U : T.left.Opens) : Over S :=
  { left := U
    right := ⟨⟨⟩⟩
    hom := U.ι ≫ T.hom }

/-- The source scheme of the object represented by an open subset is that open
subscheme. -/
theorem openOver_left (T : Over S) (U : T.left.Opens) :
    (openOver T U).left = U := rfl

/-- The structure morphism of the object represented by an open subset is the
open immersion followed by the ambient structure morphism. -/
theorem openOver_hom (T : Over S) (U : T.left.Opens) :
    (openOver T U).hom = U.ι ≫ T.hom := rfl

/-- The canonical morphism from an open subset, viewed over `S`, to its ambient
scheme over `S`. -/
def openOverHom (T : Over S) (U : T.left.Opens) : openOver T U ⟶ T :=
  Over.homMk U.ι

/-- The canonical morphism from an open subset to its ambient scheme is an
open immersion. -/
theorem openOverHom_isOpenImmersion (T : Over S) (U : T.left.Opens) :
    IsOpenImmersion (openOverHom T U).left := by
  change IsOpenImmersion U.ι
  infer_instance

/-- The morphism over `S` from the inverse image of an open subset to the open
subset itself. -/
def preimageOpenHom {T' T : Over S} (f : T' ⟶ T) (U : T.left.Opens) :
    openOver T' ((TopologicalSpace.Opens.map f.left.base).obj U) ⟶ openOver T U :=
  by
    refine Over.homMk
      (eqToHom (by rfl : (openOver T' (f.left ⁻¹ᵁ U)).left = (f.left ⁻¹ᵁ U)) ≫
        (f.left ∣_ U) ≫ eqToHom (by rfl : U = (openOver T U).left)) ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, openOver_hom]
    simp [Over.w f]

/-- The map on global sections induced by a transition in a compatible family. -/
def toPresheafMap (D : SheafData S) {T' T : Over S} (f : T' ⟶ T) :
    (D.obj T).presheaf.obj (op (⊤ : T.left.Opens)) ⟶
      (D.obj T').presheaf.obj (op (⊤ : T'.left.Opens)) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f.left.base).homEquiv
    (D.obj T) (D.obj T')) (D.pullbackMap f)).hom.app (op (⊤ : T.left.Opens))

/-- The object represented by the full open subset of `T` is canonically
isomorphic to `T` over the base. -/
def openOverTopIso (T : Over S) : openOver T (⊤ : T.left.Opens) ≅ T :=
  Over.isoMk T.left.topIso (by rfl)

/-- The transition along the inclusion of an open subset, followed by the
canonical open-embedding comparison, identifies the local sheaf on the open
with the naive restriction of the ambient local sheaf. -/
def openTransitionIso (D : SheafData S) (T : Over S) (U : T.left.Opens) :
    D.obj (openOver T U) ≅
      (U.ι.isOpenEmbedding.sheafPullback (Type u)).obj (D.obj T) :=
  (@asIso _ _ _ _ (D.pullbackMap (openOverHom T U))
    (@SheafData.isIso_of_isOpenImmersion S D _ _ (openOverHom T U)
      (openOverHom_isOpenImmersion T U))).symm ≪≫
      (U.ι.isOpenEmbedding.sheafPullbackIso (Type u)).app (D.obj T)

/-- On the full open subset, the open-transition isomorphism identifies global
sections on the open with sections of the ambient sheaf on that open. -/
def openTransitionIsoTopApp (D : SheafData S) (T : Over S) (U : T.left.Opens) :
    (D.obj (openOver T U)).presheaf.obj (op (⊤ : U.toScheme.Opens)) ≅
      (D.obj T).presheaf.obj (op U) :=
  ((TopCat.Sheaf.forget (Type u) U.toScheme.toTopCat).mapIso
    (openTransitionIso D T U)).app (op (⊤ : U.toScheme.Opens)) ≪≫
      eqToIso (congrArg
        (fun V : T.left.Opens ↦ (D.obj T).presheaf.obj (op V))
        U.ι_image_top)

/-- A pointwise isomorphism of compatible local sheaf families which commutes
with all transition maps. -/
structure Iso (D E : SheafData S) where
  /-- The isomorphism of local sheaves at each scheme over the base. -/
  app : ∀ T : Over S, D.obj T ≅ E.obj T
  /-- Compatibility of the pointwise isomorphisms with inverse-image
  transition maps. -/
  naturality : ∀ {T' T : Over S} (f : T' ⟶ T),
    D.pullbackMap f ≫ (app T').hom =
      (TopCat.Sheaf.pullback (Type u) f.left.base).map (app T).hom ≫
        E.pullbackMap f

end SheafData

/-- Explicit mutually inverse constructions between big-Zariski sheaves and
compatible families of sheaves on schemes over the base. -/
structure SheafDataEquivalence (S : Scheme.{u}) where
  /-- Restrict a big-site sheaf to a compatible local family. -/
  ofSheaf : CategoryTheory.Sheaf S.bigZariskiTopology (Type u) → SheafData S
  /-- Reconstruct a big-site sheaf from a compatible local family. -/
  toSheaf : SheafData S → CategoryTheory.Sheaf S.bigZariskiTopology (Type u)
  /-- Reconstruction after restriction recovers the original big-site sheaf. -/
  toSheaf_ofSheafIso : ∀ F, toSheaf (ofSheaf F) ≅ F
  /-- Restriction after reconstruction recovers the original local family by
  transition-compatible pointwise isomorphisms. -/
  ofSheaf_toSheafIso : ∀ D, SheafData.Iso (ofSheaf (toSheaf D)) D

end AlgebraicGeometry.Scheme.Zariski.Big
