/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Atlas restriction data for relative spectra

The chosen atlas and represented kernel pair reuse the public input and
presentation owners. Open images require an open map; an arrow on étale charts
also requires the actual commuting triangle over the algebraic space.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Functor CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

local instance : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition where
  comp_mem f g hf hg :=
    @AlgebraicGeometry.Etale.etale_comp _ _ f.left _ g.left hf hg

local instance : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderBaseChange where
  of_isPullback h hg := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
    (h.map (Over.forget S)) hg

/-- The scheme over `S` associated to an open of the atlas of `X`. -/
def atlasOpenOver (X : AlgebraicSpace S) (V : (AtlasInput.scheme X).left.Opens) : Over S :=
  Over.mk (V.ι ≫ (AtlasInput.scheme X).hom)

/-- The open immersion of an atlas open, as a morphism over `S`. -/
def atlasOpenOverHom (X : AlgebraicSpace S) (V : (AtlasInput.scheme X).left.Opens) :
    atlasOpenOver X V ⟶ AtlasInput.scheme X :=
  Over.homMk V.ι rfl

/-- An open immersion of the atlas remains étale after viewing it as a morphism of algebraic
spaces. -/
instance etale_ofOverMap_atlasOpenOverHom (X : AlgebraicSpace S)
    (V : (AtlasInput.scheme X).left.Opens) :
    Etale ((ofOverFunctor S).map (atlasOpenOverHom X V)) :=
  ⟨fun _ hφ ↦ MorphismProperty.comp_mem _ _ _ hφ
    (MorphismProperty.relative_map (F := yoneda)
      (show AlgebraicGeometry.Etale V.ι from inferInstance))⟩

/-- The morphism of atlas opens over `S` induced by an inclusion of opens. -/
def atlasOpenOverMap (X : AlgebraicSpace S) {V W : (AtlasInput.scheme X).left.Opens}
    (i : V ⟶ W) : atlasOpenOver X V ⟶ atlasOpenOver X W :=
  Over.homMk ((AtlasInput.scheme X).left.homOfLE (leOfHom i)) (by
    change (AtlasInput.scheme X).left.homOfLE (leOfHom i) ≫
      (W.ι ≫ (AtlasInput.scheme X).hom) = V.ι ≫ (AtlasInput.scheme X).hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

/-- The stored atlas supplies its canonical étale equivalence relation. -/
def relativeSpectrumAtlasPresentation (X : AlgebraicSpace S) : Presentation X :=
  Presentation.ofAtlas (AtlasInput.map X)
    (AtlasInput.representableEtale X) (AtlasInput.locallySurjective X)

/-- The kernel pair scheme `U ×_X U` of the chosen étale atlas of `X`. -/
def atlasKernelPair (X : AlgebraicSpace S) : Over S :=
  (relativeSpectrumAtlasPresentation X).R.left

/-- `atlasKernelPair X` is the source of the represented kernel pair of `AtlasInput.map X`. -/
theorem atlasKernelPair_eq (X : AlgebraicSpace S) :
    atlasKernelPair X = (relativeSpectrumAtlasPresentation X).R.left :=
  rfl

/-- The first projection `t : U ×_X U ⟶ U` of the atlas kernel pair. -/
def atlasKernelPair_t (X : AlgebraicSpace S) : atlasKernelPair X ⟶ AtlasInput.scheme X :=
  (relativeSpectrumAtlasPresentation X).R.t

/-- The second projection `s : U ×_X U ⟶ U` of the atlas kernel pair. -/
def atlasKernelPair_s (X : AlgebraicSpace S) : atlasKernelPair X ⟶ AtlasInput.scheme X :=
  (relativeSpectrumAtlasPresentation X).R.s

/-- `atlasKernelPair_t X` is the first projection of the represented kernel pair. -/
theorem atlasKernelPair_t_eq (X : AlgebraicSpace S) :
    atlasKernelPair_t X = (relativeSpectrumAtlasPresentation X).R.t :=
  rfl

/-- `atlasKernelPair_s X` is the second projection of the represented kernel pair. -/
theorem atlasKernelPair_s_eq (X : AlgebraicSpace S) :
    atlasKernelPair_s X = (relativeSpectrumAtlasPresentation X).R.s :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem relativeSpectrumAtlas_isPullback (X : AlgebraicSpace S) :
    IsPullback (yoneda.map (atlasKernelPair_t X)) (yoneda.map (atlasKernelPair_s X))
      (AtlasInput.map X) (AtlasInput.map X) := by
  let h := AtlasInput.representableEtale X
  change IsPullback
    (yoneda.map (prod.lift (h.rep.fst' (AtlasInput.map X)) (h.rep.snd (AtlasInput.map X)) ≫ prod.fst))
    (yoneda.map (prod.lift (h.rep.fst' (AtlasInput.map X)) (h.rep.snd (AtlasInput.map X)) ≫ prod.snd))
    (AtlasInput.map X) (AtlasInput.map X)
  rw [prod.lift_fst, prod.lift_snd]
  exact h.rep.isPullback' (AtlasInput.map X)

/-- The two atlas kernel-pair projections become equal after composition with `AtlasInput.map X`. -/
theorem atlasKernelPair_t_comp_eq_s_comp (X : AlgebraicSpace S) :
    (ofOverFunctor S).map (atlasKernelPair_t X) ≫ AtlasInput.map X =
      (ofOverFunctor S).map (atlasKernelPair_s X) ≫ AtlasInput.map X :=
  (relativeSpectrumAtlas_isPullback X).w

/-- The morphism `ofOver (U ×_X U) ⟶ X` induced by the atlas kernel pair. -/
def atlasKernelPairHom (X : AlgebraicSpace S) : ofOver (atlasKernelPair X) ⟶ X :=
  (ofOverFunctor S).map (atlasKernelPair_t X) ≫ AtlasInput.map X

/-- `atlasKernelPairHom X` is the kernel-pair morphism of the atlas. -/
theorem atlasKernelPairHom_eq (X : AlgebraicSpace S) :
    atlasKernelPairHom X = (ofOverFunctor S).map (atlasKernelPair_t X) ≫ AtlasInput.map X :=
  rfl

/-- The atlas kernel-pair morphism is étale. -/
instance etale_atlasKernelPairHom (X : AlgebraicSpace S) : Etale (atlasKernelPairHom X) :=
  ⟨fun _ hφ ↦ MorphismProperty.comp_mem _ _ _ hφ
    (MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (F := yoneda)
        ((AtlasInput.representableEtale X).property (AtlasInput.map X) _ _
          (relativeSpectrumAtlas_isPullback X).flip))
      (AtlasInput.representableEtale X))⟩

/-- The scheme over `S` associated to an open of the atlas kernel pair. -/
def kernelPairOpenOver (X : AlgebraicSpace S) (W : (atlasKernelPair X).left.Opens) : Over S :=
  Over.mk (W.ι ≫ (atlasKernelPair X).hom)

/-- The open immersion of a kernel-pair open, as a morphism over `S`. -/
def kernelPairOpenOverHom (X : AlgebraicSpace S) (W : (atlasKernelPair X).left.Opens) :
    kernelPairOpenOver X W ⟶ atlasKernelPair X :=
  Over.homMk W.ι rfl

/-- An open immersion of the atlas kernel pair remains étale as a morphism of algebraic spaces. -/
instance etale_ofOverMap_kernelPairOpenOverHom (X : AlgebraicSpace S)
    (W : (atlasKernelPair X).left.Opens) :
    Etale ((ofOverFunctor S).map (kernelPairOpenOverHom X W)) :=
  ⟨fun _ hφ ↦ MorphismProperty.comp_mem _ _ _ hφ
    (MorphismProperty.relative_map (F := yoneda)
      (show AlgebraicGeometry.Etale W.ι from inferInstance))⟩

/-- The morphism of kernel-pair opens over `S` induced by an inclusion of opens. -/
def kernelPairOpenOverMap (X : AlgebraicSpace S) {V W : (atlasKernelPair X).left.Opens}
    (i : V ⟶ W) : kernelPairOpenOver X V ⟶ kernelPairOpenOver X W :=
  Over.homMk ((atlasKernelPair X).left.homOfLE (leOfHom i)) (by
    change (atlasKernelPair X).left.homOfLE (leOfHom i) ≫
      (W.ι ≫ (atlasKernelPair X).hom) = V.ι ≫ (atlasKernelPair X).hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

/-- The atlas kernel-pair first projection is étale. -/
instance atlasKernelPair_t_etale (X : AlgebraicSpace S) :
    AlgebraicGeometry.Etale (atlasKernelPair_t X).left :=
  (relativeSpectrumAtlasPresentation X).isEtaleEquivalence.etale_t

/-- The atlas kernel-pair second projection is étale. -/
instance atlasKernelPair_s_etale (X : AlgebraicSpace S) :
    AlgebraicGeometry.Etale (atlasKernelPair_s X).left :=
  (relativeSpectrumAtlasPresentation X).isEtaleEquivalence.etale_s

/-- Both actual projections are open, as base changes of the étale atlas. -/
theorem atlasKernelPair_t_isOpenMap (X : AlgebraicSpace S) :
    IsOpenMap (atlasKernelPair_t X).left.base := by
  have : AlgebraicGeometry.Etale (atlasKernelPair_t X).left :=
    (AtlasInput.representableEtale X).property (AtlasInput.map X) _ _
      (relativeSpectrumAtlas_isPullback X).flip
  exact (atlasKernelPair_t X).left.isOpenMap

theorem atlasKernelPair_s_isOpenMap (X : AlgebraicSpace S) :
    IsOpenMap (atlasKernelPair_s X).left.base := by
  have : AlgebraicGeometry.Etale (atlasKernelPair_s X).left :=
    (AtlasInput.representableEtale X).property (AtlasInput.map X) _ _
      (relativeSpectrumAtlas_isPullback X)
  exact (atlasKernelPair_s X).left.isOpenMap

/-- The image of a kernel-pair open under an atlas kernel-pair projection. -/
def atlasKernelPairImage (X : AlgebraicSpace S) (φ : atlasKernelPair X ⟶ AtlasInput.scheme X)
    (hφ : IsOpenMap φ.left.base) (W : (atlasKernelPair X).left.Opens) : (AtlasInput.scheme X).left.Opens :=
  ⟨φ.left.base '' (W : Set _), hφ _ W.2⟩

/-- The carrier of `atlasKernelPairImage X φ hφ W` is the image of `W` under `φ`. -/
theorem atlasKernelPairImage_coe (X : AlgebraicSpace S)
    (φ : atlasKernelPair X ⟶ AtlasInput.scheme X) (hφ : IsOpenMap φ.left.base)
    (W : (atlasKernelPair X).left.Opens) :
    (atlasKernelPairImage X φ hφ W : Set _) = φ.left.base '' (W : Set _) :=
  rfl

/-- The morphism of schemes over `S` from a kernel-pair open to its image in the atlas. -/
def atlasKernelPairOpenOverHom (X : AlgebraicSpace S)
    (φ : atlasKernelPair X ⟶ AtlasInput.scheme X) (hφ : IsOpenMap φ.left.base)
    (W : (atlasKernelPair X).left.Opens) :
    kernelPairOpenOver X W ⟶ atlasOpenOver X (atlasKernelPairImage X φ hφ W) :=
  Over.homMk (φ.left.resLE (atlasKernelPairImage X φ hφ W) W (by
    intro x hx
    exact ⟨x, hx, rfl⟩)) (by
      change φ.left.resLE (atlasKernelPairImage X φ hφ W) W _ ≫
        ((atlasKernelPairImage X φ hφ W).ι ≫ (AtlasInput.scheme X).hom) =
        W.ι ≫ (atlasKernelPair X).hom
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w φ])

end AlgebraicGeometry.AlgebraicSpace
