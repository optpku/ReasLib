/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap65.Lemma_65_15_1_InverseImage
public import stacks_project.Chap78.Definition_78_11_1_Groupoid

/-!
# Inverse image of groupoids in algebraic spaces

Algebraic spaces and groupoids on a contained site `(C, J)` over `S` are packaged as sheaves
on `J.over S` with the atlas/diagonal data of `AlgebraicSpace.ofInverseImage`. Inverse image
along `slicePost ι S` is sheaf pullback, sent to algebraic spaces over `ι.obj S` by
`ofInverseImage`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open Functor.relativelyRepresentable MorphismProperty Opposite

noncomputable section

universe u uC

namespace AlgebraicGeometry.AlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

/-- An algebraic space on a contained big site, given as a sheaf on `J.over S` with representable
diagonal and a representable étale locally surjective atlas in the sense of
`AlgebraicSpace.ofInverseImage`. -/
structure OnSlice where
  /-- The underlying sheaf on the smaller slice. -/
  sheaf : Sheaf (J.over S) (Type u)
  /-- The diagonal of the sheaf is representable by schemes. -/
  representableDiagonal : yoneda.relativelyRepresentable (Limits.diag sheaf.obj)
  /-- A scheme over `S` presenting an étale atlas. -/
  atlasScheme : Over S
  /-- The atlas morphism from the representing scheme. -/
  atlas : yoneda.obj atlasScheme ⟶ sheaf.obj
  /-- The atlas is representable by schemes. -/
  atlas_representable : yoneda.relativelyRepresentable atlas
  /-- After inclusion into the large slice, the atlas is étale. -/
  atlas_etale : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ sheaf.obj),
    (MorphismProperty.over (@Etale)) ((slicePost ι S).map (atlas_representable.snd ξ))
  /-- After inclusion into the large slice, the atlas is étale-locally surjective. -/
  atlas_surjective : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ sheaf.obj),
    Surjective ((slicePost ι S).map (atlas_representable.snd ξ)).left

/-- Sheaf inverse image preserves fibre products of morphisms of algebraic-space sheaves. -/
def inverseImage_pullbackIso {U R : OnSlice ι J S} (s t : R.sheaf ⟶ U.sheaf) :
    (sliceInverseImage ι S J Scheme.fppfTopology).obj (pullback s t) ≅
      pullback ((sliceInverseImage ι S J Scheme.fppfTopology).map s)
        ((sliceInverseImage ι S J Scheme.fppfTopology).map t) :=
  PreservesPullback.iso (sliceInverseImage ι S J Scheme.fppfTopology) s t

/-- Inverse image of a composition morphism as a sheaf morphism, transported along the
preserved fibre product. -/
def inverseImageCompHom {U R : OnSlice ι J S} {s t : R.sheaf ⟶ U.sheaf}
    (c : pullback s t ⟶ R.sheaf) :
    pullback ((sliceInverseImage ι S J Scheme.fppfTopology).map s)
        ((sliceInverseImage ι S J Scheme.fppfTopology).map t) ⟶
      (sliceInverseImage ι S J Scheme.fppfTopology).obj R.sheaf :=
  (inverseImage_pullbackIso ι J S s t).inv ≫
    (sliceInverseImage ι S J Scheme.fppfTopology).map c

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicGeometry.AlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

/-- A groupoid in algebraic spaces on a contained big site over `S`: object and arrow sheaves
that are algebraic spaces in the sense of `OnSlice`, together with source, target, composition,
identity, and inverse. -/
structure GroupoidOnSlice where
  /-- The base algebraic space on the contained site. -/
  B : AlgebraicSpace.OnSlice ι J S
  /-- The algebraic space of objects. -/
  U : AlgebraicSpace.OnSlice ι J S
  /-- The algebraic space of arrows. -/
  R : AlgebraicSpace.OnSlice ι J S
  /-- The structure map of the object space over the base. -/
  U_hom : U.sheaf ⟶ B.sheaf
  /-- The structure map of the arrow space over the base. -/
  R_hom : R.sheaf ⟶ B.sheaf
  /-- The source map. -/
  s : R.sheaf ⟶ U.sheaf
  /-- The target map. -/
  t : R.sheaf ⟶ U.sheaf
  /-- Composition of composable arrows. -/
  c : pullback s t ⟶ R.sheaf
  /-- The identity-arrow map. -/
  e : U.sheaf ⟶ R.sheaf
  /-- The inverse-arrow map. -/
  i : R.sheaf ⟶ R.sheaf
  /-- Source is a morphism over the base. -/
  s_over : s ≫ U_hom = R_hom
  /-- Target is a morphism over the base. -/
  t_over : t ≫ U_hom = R_hom
  /-- The source of a composite is the source of its earlier arrow. -/
  comp_source : c ≫ s = pullback.snd s t ≫ s
  /-- The target of a composite is the target of its later arrow. -/
  comp_target : c ≫ t = pullback.fst s t ≫ t
  /-- Identity arrows have the specified source. -/
  identity_source : e ≫ s = 𝟙 U.sheaf
  /-- Identity arrows have the specified target. -/
  identity_target : e ≫ t = 𝟙 U.sheaf
  /-- Inversion exchanges source with target. -/
  inverse_source : i ≫ s = t
  /-- Inversion exchanges target with source. -/
  inverse_target : i ≫ t = s
  /-- Composition is associative on every test sheaf. -/
  associativity :
    ∀ {T : Sheaf (J.over S) (Type u)} (a b d : T ⟶ R.sheaf)
      (h_ab : a ≫ s = b ≫ t) (h_bd : b ≫ s = d ≫ t)
      (h_ab_d : (pullback.lift a b h_ab ≫ c) ≫ s = d ≫ t)
      (h_a_bd : a ≫ s = (pullback.lift b d h_bd ≫ c) ≫ t),
      pullback.lift (pullback.lift a b h_ab ≫ c) d h_ab_d ≫ c =
        pullback.lift a (pullback.lift b d h_bd ≫ c) h_a_bd ≫ c
  /-- Composing an arrow with the identity at its source does not change it. -/
  right_identity :
    ∀ {T : Sheaf (J.over S) (Type u)} (a : T ⟶ R.sheaf)
      (h : a ≫ s = ((a ≫ s) ≫ e) ≫ t),
      pullback.lift a ((a ≫ s) ≫ e) h ≫ c = a
  /-- Composing the identity at the target of an arrow with that arrow does not change it. -/
  left_identity :
    ∀ {T : Sheaf (J.over S) (Type u)} (a : T ⟶ R.sheaf)
      (h : ((a ≫ t) ≫ e) ≫ s = a ≫ t),
      pullback.lift ((a ≫ t) ≫ e) a h ≫ c = a
  /-- Composing an arrow after its inverse gives the identity at its target. -/
  inverse_comp :
    ∀ {T : Sheaf (J.over S) (Type u)} (a : T ⟶ R.sheaf)
      (h : a ≫ s = (a ≫ i) ≫ t),
      pullback.lift a (a ≫ i) h ≫ c = (a ≫ t) ≫ e
  /-- Composing the inverse of an arrow after it gives the identity at its source. -/
  comp_inverse :
    ∀ {T : Sheaf (J.over S) (Type u)} (a : T ⟶ R.sheaf)
      (h : (a ≫ i) ≫ s = a ≫ t),
      pullback.lift (a ≫ i) a h ≫ c = (a ≫ s) ≫ e

end AlgebraicGeometry.GroupoidAlgebraicSpace
