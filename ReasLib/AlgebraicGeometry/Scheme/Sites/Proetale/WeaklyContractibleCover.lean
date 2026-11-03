/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
public import ReasLib.CategoryTheory.Sites.MorphismProperty.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.WeaklyContractible
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Proetale.AffineWContractible

/-!
# Singleton weakly contractible covers in the pro-étale topology

Every object of the big, small, or slice pro-étale site admits a singleton
covering by a weakly contractible object. If the target is quasi-compact, that
covering object may be taken affine.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w

private theorem singleton_toPresieve {C : Type u} [Category.{v} C]
    {U V : C} (f : V ⟶ U) :
    (SemiRepresentableFamily.OverFamily.singleton.{v, u, w} f).toPresieve =
      Presieve.singleton f :=
  Presieve.ofArrows_pUnit f

private theorem coveringArrow_of_singleton_mem {C : Type u} [Category.{v} C]
    (K : Precoverage C) {U V : C} (f : V ⟶ U)
    (hf : (SemiRepresentableFamily.OverFamily.singleton.{v, u, w} f).toPresieve ∈ K U) :
    K.toGrothendieck.coveringArrows f := by
  rw [singleton_toPresieve] at hf
  simpa only [GrothendieckTopology.coveringArrows, CategoryTheory.Limits.FormalCoproduct.toSieve,
    singleton_toPresieve] using Precoverage.generate_mem_toGrothendieck hf

namespace AlgebraicGeometry.Scheme.Proetale

open CategoryTheory.Limits Opposite

private theorem isWeaklyContractible_sigma {ι : Type u} (V : ι → Scheme.{u})
    (hV : ∀ i, Scheme.proetaleTopology.IsWeaklyContractible (V i)) :
    Scheme.proetaleTopology.IsWeaklyContractible (∐ V) := by
  classical
  constructor
  intro F G pi hpi x
  have hZar : Scheme.zariskiTopology ≤ Scheme.proetaleTopology :=
    le_trans Scheme.zariskiTopology_le_etaleTopology Scheme.etaleTopology_le_proetaleTopology
  haveI : PreservesLimitsOfShape (Discrete ι) F.obj :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology
      ((isSheaf_iff_isSheaf_of_type _ _).mp (F.property.of_le hZar))
  haveI : PreservesLimitsOfShape (Discrete ι) G.obj :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology
      ((isSheaf_iff_isSheaf_of_type _ _).mp (G.property.of_le hZar))
  have hF := isLimitFanMkObjOfIsLimit F.obj (fun i ↦ op (V i))
    (fun i ↦ (Sigma.ι V i).op) (Cofan.IsColimit.op (coproductIsCoproduct V))
  have hG := isLimitFanMkObjOfIsLimit G.obj (fun i ↦ op (V i))
    (fun i ↦ (Sigma.ι V i).op) (Cofan.IsColimit.op (coproductIsCoproduct V))
  have hs (i : ι) : ∃ y, pi.hom.app (op (V i)) y = G.obj.map (Sigma.ι V i).op x :=
    (hV i).surjective_sections pi hpi _
  choose ys hys using hs
  let c : Fan (fun i ↦ F.obj.obj (op (V i))) :=
    Fan.mk PUnit (fun i ↦ ↾fun _ ↦ ys i)
  let y := hF.lift c PUnit.unit
  have hy (i : ι) : F.obj.map (Sigma.ι V i).op y = ys i :=
    ConcreteCategory.congr_hom (hF.fac c ⟨i⟩) PUnit.unit
  refine ⟨y, ?_⟩
  apply (Types.isLimitEquivSections hG).injective
  apply Subtype.ext
  funext i
  change G.obj.map (Sigma.ι V i.as).op (pi.hom.app (op (∐ V)) y) =
    G.obj.map (Sigma.ι V i.as).op x
  calc
    _ = pi.hom.app (op (V i.as)) (F.obj.map (Sigma.ι V i.as).op y) :=
      (ConcreteCategory.congr_hom (pi.hom.naturality (Sigma.ι V i.as).op) y).symm
    _ = _ := by rw [hy, hys]

end AlgebraicGeometry.Scheme.Proetale

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt

namespace AlgebraicGeometry.ChosenBigProetaleSite

end AlgebraicGeometry.ChosenBigProetaleSite
