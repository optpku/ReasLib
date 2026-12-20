/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.CategoryOfElements.Section

/-!
# Localization of a site at a set-valued presheaf

The localization site `C / G` is the opposite category of elements of `G`, equipped with the
restricted topology of the elements projection. Sheafification of `G` induces a relocalization
functor whose sheaf pushforward identifies `Sh(C / G)` with the localization of `Sh(C)` at `G#`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u z z'

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- The projection `j : C / G ⥤ C` from the opposite category of elements of a type-valued
presheaf. -/
abbrev localizationForget (G : Cᵒᵖ ⥤ Type (max w v)) : G.Elementsᵒᵖ ⥤ C :=
  (Functor.Elements.π G).leftOp

/-- The localization site `C / G` is the opposite category of elements of `G` with the
restricted topology of `localizationForget`. -/
abbrev localizationSite (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ Type (max w v)) :
    GrothendieckTopology G.Elementsᵒᵖ :=
  (localizationForget G).restrictedTopology J

private theorem localizationForget_mem_pushforward
    (G : Cᵒᵖ ⥤ Type (max w v)) {X Y : G.Elementsᵒᵖ} (S : Sieve X) (f : Y ⟶ X) :
    S.functorPushforward (localizationForget G) ((localizationForget G).map f) ↔ S f := by
  constructor
  · rintro ⟨Z, g, h, hg, heq⟩
    let k : Y ⟶ Z := (Functor.Elements.homOfMap Z.unop Y.unop h.op (by
      change G.map h.op Z.unop.val = Y.unop.val
      calc
        G.map h.op Z.unop.val = G.map h.op (G.map g.unop.hom X.unop.val) :=
          congrArg (G.map h.op) g.unop.map_val.symm
        _ = G.map (h ≫ (localizationForget G).map g).op X.unop.val :=
          (G.map_comp_apply g.unop.hom h.op X.unop.val).symm
        _ = G.map f.unop.hom X.unop.val :=
          congrArg (fun k : (localizationForget G).obj Y ⟶ (localizationForget G).obj X ↦
            G.map k.op X.unop.val) heq.symm
        _ = Y.unop.val := f.unop.map_val)).op
    have hk : k ≫ g = f := by
      apply (localizationForget G).map_injective
      exact heq.symm
    simpa only [hk] using S.downward_closed hg k
  · exact Sieve.image_mem_functorPushforward _ _

private theorem localizationForget_pushforward_functorPullback
    (G : Cᵒᵖ ⥤ Type (max w v)) {X : G.Elementsᵒᵖ}
    (S : Sieve ((localizationForget G).obj X)) :
    (S.functorPullback (localizationForget G)).functorPushforward (localizationForget G) = S := by
  apply le_antisymm (Sieve.functorPullback_pushforward_le _ _)
  intro Y f hf
  let Y' : G.Elementsᵒᵖ := op (G.elementsMk (op Y) (G.map f.op X.unop.val))
  let f' : Y' ⟶ X := (Functor.Elements.homOfMap X.unop Y'.unop f.op rfl).op
  exact ⟨Y', f', 𝟙 Y, hf, (Category.id_comp f).symm⟩

private theorem localizationForget_functorPullback_pushforward
    (G : Cᵒᵖ ⥤ Type (max w v)) {X : G.Elementsᵒᵖ} (S : Sieve X) :
    (S.functorPushforward (localizationForget G)).functorPullback (localizationForget G) = S := by
  ext Y f
  exact localizationForget_mem_pushforward G S f

private theorem localizationForget_pushforward_pullback
    (G : Cᵒᵖ ⥤ Type (max w v)) {X Y : G.Elementsᵒᵖ} (S : Sieve X) (f : Y ⟶ X) :
    (S.pullback f).functorPushforward (localizationForget G) =
      (S.functorPushforward (localizationForget G)).pullback ((localizationForget G).map f) := by
  have hinj : Function.Injective (fun T : Sieve ((localizationForget G).obj Y) ↦
      T.functorPullback (localizationForget G)) := by
    intro T R h
    exact (localizationForget_pushforward_functorPullback G T).symm.trans
      ((congrArg (Sieve.functorPushforward (localizationForget G)) h).trans
        (localizationForget_pushforward_functorPullback G R))
  apply hinj
  dsimp only
  rw [localizationForget_functorPullback_pushforward G, Sieve.functorPullback_pullback,
    localizationForget_functorPullback_pushforward G]

/-- A sieve covers on `C / G` exactly when its image under `localizationForget` covers in `J`. -/
theorem mem_localizationSite_iff (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ Type (max w v))
    {X : G.Elementsᵒᵖ} {S : Sieve X} :
    S ∈ localizationSite J G X ↔
      S.functorPushforward (localizationForget G) ∈ J ((localizationForget G).obj X) := by
  constructor
  · intro hS
    change (Precoverage.comap (localizationForget G) J.toPrecoverage).Saturate X S at hS
    induction hS with
    | of X R hR =>
        simpa only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
          Sieve.generate_map_eq_functorPushforward] using hR
    | top X => simpa using J.top_mem ((localizationForget G).obj X)
    | pullback X S _ Y f ih =>
        rw [localizationForget_pushforward_pullback]
        exact J.pullback_stable _ ih
    | transitive X S R _ _ ihS ihR =>
        apply J.transitive ihS (R.functorPushforward (localizationForget G))
        rintro Y f ⟨Z, g, h, hg, rfl⟩
        have hh := J.pullback_stable h (ihR hg)
        rw [localizationForget_pushforward_pullback] at hh
        simpa only [← Sieve.pullback_comp] using hh
  · exact (localizationForget G).mem_restrictedTopology_of_functorPushforward_mem

/-- The elements projection is continuous for `localizationSite`. -/
instance localizationForget_isContinuous (J : GrothendieckTopology C)
    (G : Cᵒᵖ ⥤ Type (max w v)) :
    Functor.IsContinuous (localizationForget G) (localizationSite J G) J := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro ℱ Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ heq
    let W : G.Elementsᵒᵖ :=
      op (G.elementsMk (op X) (G.map (f₁ ≫ (localizationForget G).map g₁).op Z.unop.val))
    let a : W ⟶ Y₁ := (Functor.Elements.homOfMap Y₁.unop W.unop f₁.op (by
      change G.map f₁.op Y₁.unop.val =
        G.map (f₁ ≫ (localizationForget G).map g₁).op Z.unop.val
      exact (congrArg (G.map f₁.op) g₁.unop.map_val.symm).trans
        (G.map_comp_apply g₁.unop.hom f₁.op Z.unop.val).symm)).op
    let b : W ⟶ Y₂ := (Functor.Elements.homOfMap Y₂.unop W.unop f₂.op (by
      change G.map f₂.op Y₂.unop.val =
        G.map (f₁ ≫ (localizationForget G).map g₁).op Z.unop.val
      exact ((congrArg (G.map f₂.op) g₂.unop.map_val.symm).trans
        (G.map_comp_apply g₂.unop.hom f₂.op Z.unop.val).symm).trans
          (congrArg (fun k : X ⟶ (localizationForget G).obj Z ↦
            G.map k.op Z.unop.val) heq.symm))).op
    apply hx a b hg₁ hg₂
    apply (localizationForget G).map_injective
    exact heq
  · exact ⟨(mem_localizationSite_iff J G).mp⟩

/-- The elements projection is cocontinuous for `localizationSite`. -/
instance localizationForget_isCocontinuous (J : GrothendieckTopology C)
    (G : Cᵒᵖ ⥤ Type (max w v)) :
    Functor.IsCocontinuous (localizationForget G) (localizationSite J G) J where
  cover_lift hS := by
    rw [mem_localizationSite_iff, localizationForget_pushforward_functorPullback]
    exact hS

/-- Fibre products on `C` yield fibre products on `C / G`. -/
instance hasPullbacks_elementsOp (G : Cᵒᵖ ⥤ Type (max w v)) [HasPullbacks C] :
    HasPullbacks G.Elementsᵒᵖ := by
  refine @hasPullbacks_of_hasLimit_cospan _ _ ?_
  intro X Y Z f g
  let F := localizationForget G
  let P : G.Elementsᵒᵖ :=
    op (G.elementsMk (op (pullback (F.map f) (F.map g)))
      (G.map (pullback.fst (F.map f) (F.map g)).op X.unop.val))
  let p₁ : P ⟶ X :=
    (Functor.Elements.homOfMap X.unop P.unop (pullback.fst (F.map f) (F.map g)).op rfl).op
  let p₂ : P ⟶ Y :=
    (Functor.Elements.homOfMap Y.unop P.unop (pullback.snd (F.map f) (F.map g)).op (by
      change G.map (pullback.snd (F.map f) (F.map g)).op Y.unop.val =
        G.map (pullback.fst (F.map f) (F.map g)).op X.unop.val
      calc
        _ = G.map (pullback.snd (F.map f) (F.map g) ≫ F.map g).op Z.unop.val :=
          (congrArg (G.map (pullback.snd (F.map f) (F.map g)).op) g.unop.map_val.symm).trans
            (G.map_comp_apply g.unop.hom (pullback.snd (F.map f) (F.map g)).op Z.unop.val).symm
        _ = G.map (pullback.fst (F.map f) (F.map g) ≫ F.map f).op Z.unop.val :=
          congrArg (fun k : pullback (F.map f) (F.map g) ⟶ F.obj Z ↦
            G.map k.op Z.unop.val) (pullback.condition (f := F.map f) (g := F.map g)).symm
        _ = G.map (pullback.fst (F.map f) (F.map g)).op X.unop.val :=
          (G.map_comp_apply f.unop.hom (pullback.fst (F.map f) (F.map g)).op Z.unop.val).trans
            (congrArg (G.map (pullback.fst (F.map f) (F.map g)).op) f.unop.map_val))).op
  have hp : p₁ ≫ f = p₂ ≫ g := by
    apply F.map_injective
    exact pullback.condition
  refine HasLimit.mk ⟨PullbackCone.mk p₁ p₂ hp, PullbackCone.IsLimit.mk hp ?_ ?_ ?_ ?_⟩
  · intro s
    let l := pullback.lift (F.map s.fst) (F.map s.snd) (F.congr_map s.condition)
    exact (Functor.Elements.homOfMap P.unop s.pt.unop l.op (by
      change G.map l.op (G.map (pullback.fst (F.map f) (F.map g)).op X.unop.val) = s.pt.unop.val
      exact (G.map_comp_apply (pullback.fst (F.map f) (F.map g)).op l.op X.unop.val).symm.trans
        ((congrArg (fun k : F.obj s.pt ⟶ F.obj X ↦ G.map k.op X.unop.val)
          (pullback.lift_fst (F.map s.fst) (F.map s.snd) (F.congr_map s.condition))).trans
            s.fst.unop.map_val))).op
  · intro s
    apply F.map_injective
    exact pullback.lift_fst _ _ _
  · intro s
    apply F.map_injective
    exact pullback.lift_snd _ _ _
  · intro s m h₁ h₂
    apply F.map_injective
    apply pullback.hom_ext
    · exact (F.congr_map h₁).trans (pullback.lift_fst _ _ _).symm
    · exact (F.congr_map h₂).trans (pullback.lift_snd _ _ _).symm

/-- Equalizers on `C` yield equalizers on `C / G`. -/
instance hasEqualizers_elementsOp (G : Cᵒᵖ ⥤ Type (max w v)) [HasEqualizers C] :
    HasEqualizers G.Elementsᵒᵖ := by
  refine @hasEqualizers_of_hasLimit_parallelPair _ _ ?_
  intro X Y f g
  let F := localizationForget G
  let E : G.Elementsᵒᵖ :=
    op (G.elementsMk (op (equalizer (F.map f) (F.map g)))
      (G.map (equalizer.ι (F.map f) (F.map g)).op X.unop.val))
  let ι : E ⟶ X :=
    (Functor.Elements.homOfMap X.unop E.unop (equalizer.ι (F.map f) (F.map g)).op rfl).op
  have hι : ι ≫ f = ι ≫ g := by
    apply F.map_injective
    exact equalizer.condition (F.map f) (F.map g)
  refine HasLimit.mk ⟨Fork.ofι ι hι, Fork.IsLimit.mk _ ?_ ?_ ?_⟩
  · intro s
    let l := equalizer.lift (F.map s.ι) (F.congr_map s.condition)
    exact (Functor.Elements.homOfMap E.unop s.pt.unop l.op (by
      change G.map l.op (G.map (equalizer.ι (F.map f) (F.map g)).op X.unop.val) = s.pt.unop.val
      exact (G.map_comp_apply (equalizer.ι (F.map f) (F.map g)).op l.op X.unop.val).symm.trans
        ((congrArg (fun k : F.obj s.pt ⟶ F.obj X ↦ G.map k.op X.unop.val)
          (equalizer.lift_ι (F.map s.ι) (F.congr_map s.condition))).trans s.ι.unop.map_val))).op
  · intro s
    apply F.map_injective
    exact equalizer.lift_ι _ _
  · intro s m hm
    apply F.map_injective
    apply equalizer.hom_ext
    exact (F.congr_map hm).trans (equalizer.lift_ι _ _).symm

variable (J : GrothendieckTopology C)

/-- Inverse image along `j : C / G ⥤ C`. -/
abbrev elementsOpInverseImage (G : Cᵒᵖ ⥤ Type (max w v)) (A : Type z) [Category.{z'} A] :
    Sheaf J A ⥤ Sheaf (localizationSite J G) A :=
  (localizationForget G).sheafPushforwardContinuous A (localizationSite J G) J

variable [HasWeakSheafify J (Type (max w v))]

/-- The site functor `C / G ⥤ C / G#` induced by the sheafification unit of `G`. -/
def sheafificationRelocalization (G : Cᵒᵖ ⥤ Type (max w v)) :
    G.Elementsᵒᵖ ⥤ ((presheafToSheaf J (Type (max w v))).obj G).obj.Elementsᵒᵖ :=
  (NatTrans.mapElements (toSheafify J G)).op

/-- Relocalization along sheafification commutes with the projections to `C`. -/
theorem sheafificationRelocalization_comp_projection (G : Cᵒᵖ ⥤ Type (max w v)) :
    sheafificationRelocalization J G ⋙
        localizationForget ((presheafToSheaf J (Type (max w v))).obj G).obj =
      localizationForget G :=
  rfl

private theorem elementsMap_compatiblePreserving
    {G H : Cᵒᵖ ⥤ Type (max w v)} (α : G ⟶ H)
    (K : GrothendieckTopology H.Elementsᵒᵖ) :
    CompatiblePreserving.{z} K (NatTrans.mapElements α).op := by
  constructor
  intro ℱ Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ heq
  let F := α.mapElements.op
  have heq' : g₁.unop.hom ≫ f₁.unop.hom = g₂.unop.hom ≫ f₂.unop.hom :=
    congrArg (fun k : X ⟶ F.obj Z ↦ k.unop.hom) heq
  let W : G.Elementsᵒᵖ := op (G.elementsMk X.unop.obj (G.map f₁.unop.hom Y₁.unop.val))
  let a : W ⟶ Y₁ := (Functor.Elements.homOfMap Y₁.unop W.unop f₁.unop.hom rfl).op
  let b : W ⟶ Y₂ := (Functor.Elements.homOfMap Y₂.unop W.unop f₂.unop.hom (by
    change G.map f₂.unop.hom Y₂.unop.val = G.map f₁.unop.hom Y₁.unop.val
    calc
      _ = G.map (g₂.unop.hom ≫ f₂.unop.hom) Z.unop.val :=
        (congrArg (G.map f₂.unop.hom) g₂.unop.map_val.symm).trans
          (G.map_comp_apply g₂.unop.hom f₂.unop.hom Z.unop.val).symm
      _ = G.map (g₁.unop.hom ≫ f₁.unop.hom) Z.unop.val :=
        congrArg (fun k : Z.unop.obj ⟶ X.unop.obj ↦ G.map k Z.unop.val) heq'.symm
      _ = G.map f₁.unop.hom Y₁.unop.val :=
        (G.map_comp_apply g₁.unop.hom f₁.unop.hom Z.unop.val).trans
          (congrArg (G.map f₁.unop.hom) g₁.unop.map_val))).op
  have hab : a ≫ g₁ = b ≫ g₂ := by
    apply Quiver.Hom.unop_inj
    exact Functor.Elements.hom_ext heq'
  let e : X ≅ F.obj W :=
    (Functor.Elements.isoMk (x := (F.obj W).unop) (y := X.unop) (Iso.refl X.unop.obj) (by
      change H.map (𝟙 X.unop.obj) (α.app X.unop.obj (G.map f₁.unop.hom Y₁.unop.val)) = X.unop.val
      exact (H.map_id_apply _ _).trans
        ((α.naturality_apply f₁.unop.hom Y₁.unop.val).trans f₁.unop.map_val))).op
  have ha : e.hom ≫ F.map a = f₁ := by
    apply (localizationForget H).map_injective
    exact Category.id_comp _
  have hb : e.hom ≫ F.map b = f₂ := by
    apply (localizationForget H).map_injective
    exact Category.id_comp _
  have hh := congrArg (fun t ↦ ℱ.obj.map e.hom.op t) (hx a b hg₁ hg₂ hab)
  change ℱ.obj.map e.hom.op (ℱ.obj.map (F.map a).op (x g₁ hg₁)) =
    ℱ.obj.map e.hom.op (ℱ.obj.map (F.map b).op (x g₂ hg₂)) at hh
  have h₁ : ℱ.obj.map e.hom.op (ℱ.obj.map (F.map a).op (x g₁ hg₁)) =
      ℱ.obj.map f₁.op (x g₁ hg₁) :=
    (ℱ.obj.map_comp_apply (F.map a).op e.hom.op (x g₁ hg₁)).symm.trans
      (congrArg (fun k : X ⟶ F.obj Y₁ ↦ ℱ.obj.map k.op (x g₁ hg₁)) ha)
  have h₂ : ℱ.obj.map e.hom.op (ℱ.obj.map (F.map b).op (x g₂ hg₂)) =
      ℱ.obj.map f₂.op (x g₂ hg₂) :=
    (ℱ.obj.map_comp_apply (F.map b).op e.hom.op (x g₂ hg₂)).symm.trans
      (congrArg (fun k : X ⟶ F.obj Y₂ ↦ ℱ.obj.map k.op (x g₂ hg₂)) hb)
  exact h₁.symm.trans (hh.trans h₂)

/-- Sheafification relocalization is continuous for the two localization topologies. -/
instance sheafificationRelocalization_isContinuous (G : Cᵒᵖ ⥤ Type (max w v)) :
    Functor.IsContinuous (sheafificationRelocalization J G)
      (localizationSite J G)
      (localizationSite J ((presheafToSheaf J (Type (max w v))).obj G).obj) := by
  apply Functor.isContinuous_of_coverPreserving
  · exact elementsMap_compatiblePreserving _ _
  · constructor
    intro X S hS
    apply (mem_localizationSite_iff J
      ((presheafToSheaf J (Type (max w v))).obj G).obj).mpr
    change (S.functorPushforward (sheafificationRelocalization J G)).functorPushforward
      (localizationForget ((presheafToSheaf J (Type (max w v))).obj G).obj) ∈
        J ((localizationForget G).obj X)
    rw [← Sieve.functorPushforward_comp]
    exact (mem_localizationSite_iff J G).mp hS

/-- Sheafification relocalization is cocontinuous for the two localization topologies. -/
instance sheafificationRelocalization_isCocontinuous (G : Cᵒᵖ ⥤ Type (max w v)) :
    Functor.IsCocontinuous (sheafificationRelocalization J G)
      (localizationSite J G)
      (localizationSite J ((presheafToSheaf J (Type (max w v))).obj G).obj) where
  cover_lift {U} {S} hS := by
    have h := (localizationForget G).cover_lift (localizationSite J G) J (U := U)
      ((mem_localizationSite_iff J
        ((presheafToSheaf J (Type (max w v))).obj G).obj).mp hS)
    have heq :
        (S.functorPushforward
          (localizationForget ((presheafToSheaf J (Type (max w v))).obj G).obj)).functorPullback
            (X := U) (localizationForget G) =
              S.functorPullback (X := U) (sheafificationRelocalization J G) := by
      exact (Sieve.functorPullback_comp (X := U) (sheafificationRelocalization J G)
        (localizationForget ((presheafToSheaf J (Type (max w v))).obj G).obj) _).trans
          (congrArg (Sieve.functorPullback (sheafificationRelocalization J G))
            (localizationForget_functorPullback_pushforward
              ((presheafToSheaf J (Type (max w v))).obj G).obj
              (X := (sheafificationRelocalization J G).obj U) S))
    rwa [heq] at h

end CategoryTheory.Presheaf
