/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism

/-!
# Étale images as open subspaces

An étale morphism from a scheme to an algebraic space factors through the open subspace
cut out by its image of points as a surjective étale morphism. The original kernel pair
remains a kernel pair of that lift, and the same relation presents the open image as `U/R`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Points

end Points

namespace OpenSubspace

private theorem inclusion_presheaf_mono {S : Scheme.{u}} {X : AlgebraicSpace S}
    (X' : OpenSubspace X) : Mono (C := (Over S)ᵒᵖ ⥤ Type u) X'.ι := by
  apply MorphismProperty.presheaf_monomorphisms_le_monomorphisms (C := Over S) X'.ι
  apply MorphismProperty.relative_monotone _ _ X'.isOpenImmersion.presheaf
  intro U V j hj
  letI : AlgebraicGeometry.IsOpenImmersion j.left := hj
  exact Over.mono_of_mono_left j

private theorem inclusion_mono {S : Scheme.{u}} {X : AlgebraicSpace S}
    (X' : OpenSubspace X) : Mono X'.ι := by
  letI := inclusion_presheaf_mono X'
  exact ⟨fun {Z} g h e ↦ (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) X'.ι).mp e⟩

private theorem etale_of_factorization {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    {f : ofOver U ⟶ X} (hf : (MorphismProperty.over (@Etale)).presheaf f)
    (X' : OpenSubspace X) {f' : ofOver U ⟶ X'.X} (hfac : f' ≫ X'.ι = f) :
    (MorphismProperty.over (@Etale)).presheaf f' := by
  letI := inclusion_presheaf_mono X'
  have hfac' : CategoryStruct.comp (obj := (Over S)ᵒᵖ ⥤ Type u) f' X'.ι = f := hfac
  refine ⟨?_, ?_⟩
  intro T p
  have hpb := hf.rep.isPullback (p ≫ X'.ι)
  have hcomm : hf.rep.fst (p ≫ X'.ι) ≫ f' =
      yoneda.map (hf.rep.snd (p ≫ X'.ι)) ≫ p := by
    apply (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) X'.ι).mp
    exact (Category.assoc (obj := (Over S)ᵒᵖ ⥤ Type u)
      (hf.rep.fst (p ≫ X'.ι)) f' X'.ι).trans <|
        (congrArg (fun g ↦ hf.rep.fst (p ≫ X'.ι) ≫ g) hfac').trans <|
          hpb.w.trans (Category.assoc (obj := (Over S)ᵒᵖ ⥤ Type u)
            (yoneda.map (hf.rep.snd (p ≫ X'.ι))) p X'.ι).symm
  refine ⟨hf.rep.pullback (p ≫ X'.ι), hf.rep.snd (p ≫ X'.ι),
    hf.rep.fst (p ≫ X'.ι), ?_⟩
  have hbase : IsPullback p (𝟙 (yoneda.obj T)) X'.ι (p ≫ X'.ι) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  exact IsPullback.of_bot (by simpa only [Category.comp_id, hfac'] using hpb) hcomm hbase
  intro T V p fst snd h
  have hbase : IsPullback p (𝟙 (yoneda.obj T)) X'.ι (p ≫ X'.ι) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  apply hf.property (p ≫ X'.ι) fst snd
  simpa only [Category.comp_id, hfac'] using h.paste_vert hbase

end OpenSubspace

end AlgebraicGeometry.AlgebraicSpace
