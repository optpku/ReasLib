/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.FreeRepresentable
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Pullback of module presheaves with independent indexing universes

Lifted free representables give presentations of module presheaves and hence
left adjoints to pushforward without requiring the indexing categories to be small.
-/

@[expose] public section

open CategoryTheory Limits Opposite Functor

noncomputable section

universe u v

namespace PresheafOfModules.MixedUniversePullback

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{max u v}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The morphism corresponding to a section takes the lifted identity generator to it. -/
theorem freeRepresentableEquiv_symm_app (M : PresheafOfModules.{max u v} R) (X : C)
    (x : M.obj (op X)) :
    (freeRepresentableEquiv.symm x).app (op X) (ModuleCat.freeMk (ULift.up (𝟙 X))) = x := by
  exact freeRepresentableEquiv.apply_symm_apply x

private abbrev generator {M : PresheafOfModules.{max u v} R} (m : M.Elements) :=
  freeRepresentable R m.1.unop

private abbrev generatorMap {M : PresheafOfModules.{max u v} R} (m : M.Elements) :
    generator m ⟶ M := freeRepresentableEquiv.symm m.2

private abbrev generators (M : PresheafOfModules.{max u v} R) :=
  ∐ (generator (M := M))

private def evaluationMap (M : PresheafOfModules.{max u v} R) : generators M ⟶ M :=
  Sigma.desc generatorMap

private def generatorSection {M : PresheafOfModules.{max u v} R} (m : M.Elements) :
    (generators M).obj m.1 :=
  (Sigma.ι (generator (M := M)) m).app _ (ModuleCat.freeMk (ULift.up (𝟙 _)))

private lemma evaluationMap_generatorSection {M : PresheafOfModules.{max u v} R}
    (m : M.Elements) :
    (evaluationMap M).app _ (generatorSection m) = m.2 := by
  have h := ConcreteCategory.congr_hom
    ((evaluation R m.1 ⋙ forget _).congr_map
      (Sigma.ι_comp_desc (generatorMap (M := M)) m)) (ModuleCat.freeMk (ULift.up (𝟙 _)))
  exact h.trans (freeRepresentableEquiv_symm_app M m.1.unop m.2)

private instance evaluationMap_epi (M : PresheafOfModules.{max u v} R) :
    Epi (evaluationMap M) :=
  epi_of_surjective (fun X m ↦ ⟨generatorSection (M.elementsMk X m),
    evaluationMap_generatorSection (M.elementsMk X m)⟩)

private def relations (M : PresheafOfModules.{max u v} R) :
    generators (kernel (evaluationMap M)) ⟶ generators M :=
  evaluationMap (kernel (evaluationMap M)) ≫ kernel.ι _

private lemma relations_evaluationMap (M : PresheafOfModules.{max u v} R) :
    relations M ≫ evaluationMap M = 0 := by
  simp [relations]

private abbrev presentation (M : PresheafOfModules.{max u v} R) :
    CokernelCofork (relations M) :=
  CokernelCofork.ofπ _ (relations_evaluationMap M)

private def presentationIsColimit (M : PresheafOfModules.{max u v} R) :
    IsColimit (presentation M) := by
  let S := ShortComplex.mk _ _ (relations_evaluationMap M)
  let T := ShortComplex.mk _ _ (kernel.condition (evaluationMap M))
  let φ : S ⟶ T :=
    { τ₁ := evaluationMap _
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (T.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

variable {D : Type u} [Category.{v} D] {F : C ⥤ D}
  {R : Dᵒᵖ ⥤ RingCat.{max u v}} {S : Cᵒᵖ ⥤ RingCat.{max u v}}
  (φ : S ⟶ F.op ⋙ R)

private def freeCorepresentable (X : C) :
    (pushforward φ ⋙ coyoneda.obj (op (freeRepresentable S X))).CorepresentableBy
      (freeRepresentable R (F.obj X)) where
  homEquiv {M} := freeRepresentableEquiv.trans
    (freeRepresentableEquiv (M := (pushforward φ).obj M)).symm
  homEquiv_comp {M N} g f := freeRepresentableEquiv.injective (by
    dsimp
    erw [Equiv.apply_symm_apply, freeRepresentableEquiv_comp]
    conv_rhs => erw [freeRepresentableEquiv_comp]
    erw [Equiv.apply_symm_apply]
    rfl)

private lemma pullbackObjIsDefined_free (X : C) :
    pullbackObjIsDefined φ (freeRepresentable S X) :=
  (freeCorepresentable φ X).isCorepresentable

private lemma pullbackObjIsDefined_eq_top :
    pullbackObjIsDefined.{max u v} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply leftAdjointObjIsDefined_of_isColimit (presentationIsColimit M)
  rintro (_ | _)
  all_goals
    apply leftAdjointObjIsDefined_colimit _
      (fun _ ↦ pullbackObjIsDefined_free φ _)

/-- Pushforward of module presheaves has a left adjoint when coefficients contain
both the object and morphism universes of the indexing categories. -/
instance isRightAdjoint : (pushforward.{max u v} φ).IsRightAdjoint :=
  isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (pullbackObjIsDefined_eq_top φ)

end PresheafOfModules.MixedUniversePullback
