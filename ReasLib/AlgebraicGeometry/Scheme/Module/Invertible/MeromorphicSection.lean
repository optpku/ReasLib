/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Meromorphic
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents
import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.Reduced

/-!
# Regular meromorphic sections of invertible modules

An invertible module admits a regular meromorphic section when the scheme is integral, when it is
reduced with finitely many irreducible components on quasi-compact opens, or when it is locally
Noetherian without embedded points.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The stalk of a constant presheaf is canonically its constant value. -/
private noncomputable def constantPresheafStalkIsoForMeromorphicSections
    {Y : TopCat.{u}} (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasColimits C] (A : C) (x : Y) :
    TopCat.Presheaf.stalk ((Functor.const (Opens Y)ᵒᵖ).obj A) x ≅ A := by
  let P : Y.Presheaf C := (Functor.const (Opens Y)ᵒᵖ).obj A
  let c : CategoryTheory.Limits.Cocone ((OpenNhds.inclusion x).op ⋙ P) :=
    CategoryTheory.Limits.Cocone.mk A
      { app := fun _ ↦ 𝟙 A
        naturality := fun _ _ _ ↦ by
          change 𝟙 A ≫ 𝟙 A = 𝟙 A ≫ 𝟙 A
          simp }
  let q : P.stalk x ⟶ A := CategoryTheory.Limits.colimit.desc _ c
  refine
    { hom := q
      inv := P.Γgerm x
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply TopCat.Presheaf.stalk_hom_ext P
    intro U hxU
    erw [← Category.assoc]
    dsimp only [q, TopCat.Presheaf.germ]
    erw [CategoryTheory.Limits.colimit.ι_desc]
    dsimp only [c]
    erw [Category.id_comp, Category.comp_id]
    have e :=
      (P.map_germ_eq_Γgerm (i := homOfLE (show U ≤ ⊤ from le_top)) x hxU).symm
    erw [Category.id_comp] at e
    exact eq_of_heq (heq_of_eq e)
  · change P.Γgerm x ≫ q = 𝟙 A
    dsimp only [TopCat.Presheaf.Γgerm, q]
    erw [CategoryTheory.Limits.colimit.ι_desc]

/-- The stalk of a constant sheaf is canonically isomorphic to its constant value. -/
private noncomputable def constantSheafStalkIsoForMeromorphicSections
    {Y : TopCat.{u}} (C : Type v) [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    (A : C) (x : Y) :
    TopCat.Presheaf.stalk
        ((constantSheaf (Opens.grothendieckTopology Y) C).obj A).1 x ≅ A := by
  let P : Y.Presheaf C := (Functor.const (Opens Y)ᵒᵖ).obj A
  let a := (TopCat.Presheaf.stalkFunctor C x).map
    (toSheafify (Opens.grothendieckTopology Y) P)
  have ha : IsIso a := by
    dsimp only [a, P]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C _
  exact (@asIso _ _ _ _ a ha).symm ≪≫
    constantPresheafStalkIsoForMeromorphicSections C A x

/-- Specialization maps of a sheaf isomorphic to a constant sheaf are isomorphisms. -/
private theorem stalkSpecializesIsIsoOfIsomorphicConstant
    {Y : TopCat.{u}} {C : Type v} [Category.{u} C]
    [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasColimits C]
    [HasWeakSheafify (Opens.grothendieckTopology Y) C]
    (F : Y.Sheaf C) (A : C)
    (hF : IsIsomorphic F
      ((constantSheaf (Opens.grothendieckTopology Y) C).obj A))
    {x y : Y} (h : x ⤳ y) : IsIso (F.presheaf.stalkSpecializes h) := by
  classical
  let P : Y.Presheaf C := (Functor.const (Opens Y)ᵒᵖ).obj A
  let qx := constantPresheafStalkIsoForMeromorphicSections C A x
  let qy := constantPresheafStalkIsoForMeromorphicSections C A y
  have hP : P.stalkSpecializes h ≫ qx.hom = qy.hom := by
    apply TopCat.Presheaf.stalk_hom_ext P
    intro U hyU
    erw [P.germ_stalkSpecializes_assoc]
    dsimp only [qx, qy, constantPresheafStalkIsoForMeromorphicSections]
    erw [CategoryTheory.Limits.colimit.ι_desc,
      CategoryTheory.Limits.colimit.ι_desc]
  -- Local instance justification (proof-local temporary data): identify constant-presheaf stalks.
  letI hPsp : IsIso (P.stalkSpecializes h) := by
    -- Local instance justification (proof-local temporary data): use the constant-stalk comparison.
    haveI : IsIso (P.stalkSpecializes h ≫ qx.hom) := by
      rw [hP]
      infer_instance
    exact IsIso.of_isIso_comp_right _ qx.hom
  let Q := (constantSheaf (Opens.grothendieckTopology Y) C).obj A
  let a (z : Y) := (TopCat.Presheaf.stalkFunctor C z).map
    (toSheafify (Opens.grothendieckTopology Y) P)
  -- Local instance justification (proof-local temporary data): sheafification preserves the x-stalk.
  letI hax : IsIso (a x) := by
    dsimp only [a, P]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C _
  -- Local instance justification (proof-local temporary data): sheafification preserves the y-stalk.
  letI hay : IsIso (a y) := by
    dsimp only [a, P]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y C _
  have hQ : P.stalkSpecializes h ≫ a x = a y ≫
      TopCat.Presheaf.stalkSpecializes Q.1 h :=
    TopCat.Presheaf.stalkSpecializes_stalkFunctor_map
      (toSheafify (Opens.grothendieckTopology Y) P) h
  -- Local instance justification (proof-local temporary data): cancel the sheafification comparisons.
  letI hQsp : IsIso (TopCat.Presheaf.stalkSpecializes Q.1 h) := by
    -- Local instance justification (proof-local temporary data): use the specialization square.
    haveI : IsIso (a y ≫ TopCat.Presheaf.stalkSpecializes Q.1 h) := by
      rw [← hQ]
      exact IsIso.comp_isIso' hPsp hax
    exact IsIso.of_isIso_comp_left (a y) _
  let e := Classical.choice hF
  -- Local instance justification (proof-local temporary data): apply the chosen isomorphism at x.
  letI hex : IsIso ((TopCat.Presheaf.stalkFunctor C x).map e.hom.hom) := by
    infer_instance
  -- Local instance justification (proof-local temporary data): apply the chosen isomorphism at y.
  letI hey : IsIso ((TopCat.Presheaf.stalkFunctor C y).map e.hom.hom) := by
    infer_instance
  have he : F.presheaf.stalkSpecializes h ≫
      (TopCat.Presheaf.stalkFunctor C x).map e.hom.hom =
        (TopCat.Presheaf.stalkFunctor C y).map e.hom.hom ≫
          TopCat.Presheaf.stalkSpecializes Q.1 h :=
    TopCat.Presheaf.stalkSpecializes_stalkFunctor_map e.hom.hom h
  -- Local instance justification (proof-local temporary data): use the naturality square.
  haveI : IsIso (F.presheaf.stalkSpecializes h ≫
      (TopCat.Presheaf.stalkFunctor C x).map e.hom.hom) := by
    rw [he]
    exact IsIso.comp_isIso' hey hQsp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (F.presheaf.stalkSpecializes h)
    ((TopCat.Presheaf.stalkFunctor C x).map e.hom.hom) hex inferInstance

/-- On a space with a generic point, the generic germ is injective for a sheaf isomorphic to a
constant sheaf. -/
private theorem genericGermInjectiveOfIsomorphicConstant
    (X : Scheme.{u}) [IsIntegral X] (F : X.toTopCat.Sheaf AddCommGrpCat.{u})
    (A : AddCommGrpCat.{u})
    (hF : IsIsomorphic F
      ((constantSheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat).obj A)) :
    Function.Injective (F.presheaf.Γgerm (genericPoint X)).hom := by
  intro s t hst
  apply TopCat.Presheaf.section_ext F ⊤ s t
  intro x hx
  let h : Specializes (genericPoint X) x := (genericPoint_spec X).specializes trivial
  -- Local instance justification (proof-local temporary data): compare with constant-sheaf specialization.
  letI : IsIso (F.presheaf.stalkSpecializes h) :=
    stalkSpecializesIsIsoOfIsomorphicConstant F A hF h
  apply (ConcreteCategory.bijective_of_isIso (F.presheaf.stalkSpecializes h)).1
  simpa only [TopCat.Presheaf.Γgerm,
    TopCat.Presheaf.germ_stalkSpecializes_apply] using hst

namespace Scheme.Modules.Invertible

end Scheme.Modules.Invertible

namespace Scheme.Modules.Invertible

end Scheme.Modules.Invertible

namespace Scheme.Modules.Invertible

end Scheme.Modules.Invertible

end AlgebraicGeometry
