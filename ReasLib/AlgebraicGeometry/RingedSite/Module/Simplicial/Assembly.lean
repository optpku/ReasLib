/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Simplicial
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-! # Assembly and evaluation of module sheaves on the simplicial site -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite

noncomputable section

-- Private implementation maps occur in the bodies of exposed public constructions.
set_option backward.privateInPublic true

universe u

namespace CategoryTheory.SimplicialSite

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [GrothendieckTopology.HasSheafCompose (topology J)
    (forget₂ CommRingCat.{u} RingCat.{u})]

/-- The opposite product morphism keeping the simplicial degree fixed. -/
private def degreeSliceHom (n : SimplexCategoryᵒᵖ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    op (n.unop, U.unop) ⟶ op (n.unop, V.unop) :=
  Quiver.Hom.op (⟨𝟙 n.unop, f.unop⟩ : (n.unop, V.unop) ⟶ (n.unop, U.unop))

/-- The opposite product morphism keeping the site object fixed. -/
private def simplexSliceHom {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (U : Cᵒᵖ) :
    op (n.unop, U.unop) ⟶ op (m.unop, U.unop) :=
  Quiver.Hom.op (⟨f.unop, 𝟙 U.unop⟩ : (m.unop, U.unop) ⟶ (n.unop, U.unop))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [GrothendieckTopology.HasSheafCompose (topology J)
      (forget₂ CommRingCat.{u} RingCat.{u})] in
private theorem assemblyDegreeInclusion_isContinuous (n : SimplexCategory) :
    (Prod.sectR n C).IsContinuous J (topology J) := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
    have h₁ : f₁.1 = f₂.1 :=
      (Category.comp_id f₁.1).symm.trans
        ((congrArg (fun q ↦ q.1) h).trans (Category.comp_id f₂.1))
    have h₂ : f₁.2 ≫ g₁ = f₂.2 ≫ g₂ := congrArg (fun q ↦ q.2) h
    let p : W ⟶ (Prod.sectR n C).obj W.2 := Prod.mkHom f₁.1 (𝟙 W.2)
    have e₁ : p ≫ (Prod.sectR n C).map f₁.2 = f₁ := by
      apply Prod.ext
      · exact Category.comp_id f₁.1
      · exact Category.id_comp f₁.2
    have e₂ : p ≫ (Prod.sectR n C).map f₂.2 = f₂ := by
      apply Prod.ext
      · exact (Category.comp_id f₁.1).trans h₁
      · exact Category.id_comp f₂.2
    rw [← e₁, ← e₂]
    change F.obj.map (((Prod.sectR n C).map f₁.2).op ≫ p.op) (x g₁ hg₁) =
      F.obj.map (((Prod.sectR n C).map f₂.2).op ≫ p.op) (x g₂ hg₂)
    simp only [Functor.map_comp, types_comp_apply]
    exact congrArg (F.obj.map p.op) (hx f₁.2 f₂.2 hg₁ hg₂ h₂)
  · constructor
    intro U S hS
    obtain ⟨ι, V, f, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.ofArrows, ← Sieve.generate_map_eq_functorPushforward,
      Presieve.map_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    exact ⟨ι, V, f, rfl, hS⟩

section ConstantCoefficients

variable (B : Sheaf J CommRingCat.{u})

variable [UnivLE.{u, u}] [HasSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasSheafify (topology J) AddCommGrpCat.{u}]
variable [GrothendieckTopology.WEqualsLocallyBijective (topology J) AddCommGrpCat.{u}]

variable [HasDerivedCategory (SimplexCategoryᵒᵖ ⥤ ringedSiteModuleCategory J B)]

end ConstantCoefficients

end CategoryTheory.SimplicialSite
