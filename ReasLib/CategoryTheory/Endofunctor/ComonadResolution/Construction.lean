/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Generators
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0G5N

# Canonical simplicial resolutions of comonads

This leaf makes the generated resolution canonical: it is functorial in the Mathlib `Comonad`,
carries a realization witness, and is canonically isomorphic to every realization of the same
iterated-endofunctor formulas.
-/

@[expose] public section

open Opposite
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Augmentation
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Comonad

variable (G : Comonad C)

/-- A simplicial endofunctor object realizes the iterated resolution formulas of `G`. -/
@[stacks 0G5N "comonad resolution realization predicate"]
abbrev Realizes (G : Comonad C) (U : SimplicialObject (C ⥤ C)) : Prop :=
  EndofunctorResolution.Realization G.ε G.δ U

/-- The right counit identity in the iterated-endofunctor presentation of a comonad. -/
@[stacks 0G5N "comonad resolution right counit"]
theorem simplicialResolution.right_counit :
    IteratedEndofunctor.degeneracy G.δ 0 0 ≫
      IteratedEndofunctor.face G.ε 0 0 = 𝟙 G.toFunctor := by
  ext X
  change G.δ.app X ≫ (G.map (G.ε.app X) ≫ 𝟙 _) = 𝟙 _
  simpa only [Category.comp_id] using G.right_counit X

/-- The left counit identity in the iterated-endofunctor presentation of a comonad. -/
@[stacks 0G5N "comonad resolution left counit"]
theorem simplicialResolution.left_counit :
    IteratedEndofunctor.degeneracy G.δ 0 0 ≫
      IteratedEndofunctor.face G.ε 0 1 = 𝟙 G.toFunctor := by
  ext X
  change G.δ.app X ≫ (G.ε.app (G.obj X) ≫ 𝟙 _) = 𝟙 _
  simpa only [Category.comp_id] using G.left_counit X

/-- Coassociativity in the iterated-endofunctor presentation of a comonad. -/
@[stacks 0G5N "comonad resolution coassociativity"]
theorem simplicialResolution.coassoc :
    IteratedEndofunctor.degeneracy G.δ 0 0 ≫
        IteratedEndofunctor.degeneracy G.δ 1 0 =
      IteratedEndofunctor.degeneracy G.δ 0 0 ≫
        IteratedEndofunctor.degeneracy G.δ 1 1 := by
  ext X
  change G.δ.app X ≫ G.map (G.δ.app X) =
    G.δ.app X ≫ (G.δ.app (G.obj X) ≫ 𝟙 _)
  simpa only [Category.comp_id] using G.coassoc X

/-- The raw degreewise component induced between the canonical resolutions of two comonads. -/
@[stacks 0G5N "component of the comonad resolution map"]
noncomputable def simplicialResolution.homApp {G H : Comonad C} (α : G ⟶ H)
    (Δ : SimplexCategoryᵒᵖ) :
    G.toFunctor ⁺⦋Δ.unop.len⦌ ⟶ H.toFunctor ⁺⦋Δ.unop.len⦌ :=
  Endofunctor.iterate.map α.toNatTrans (Δ.unop.len + 1)

set_option backward.isDefEq.respectTransparency false in
private theorem resolution_face_naturality {G H : Comonad C} (α : G ⟶ H)
    (n : ℕ) (i : Fin (n + 2)) :
    IteratedEndofunctor.face G.ε n i ≫ Endofunctor.iterate.map α.toNatTrans (n + 1) =
      Endofunctor.iterate.map α.toNatTrans (n + 2) ≫ IteratedEndofunctor.face H.ε n i := by
  induction n with
  | zero =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        ext X
        simp only [NatTrans.comp_app, Endofunctor.iterate.map.succ_app,
          Endofunctor.iterate.map.zero, NatTrans.id_app]
        change (G.ε.app (G.obj X) ≫ 𝟙 _) ≫ (α.app X ≫ H.map (𝟙 X)) =
          (α.app (G.obj X) ≫ H.map (α.app X ≫ H.map (𝟙 X))) ≫
            (H.ε.app (H.obj X) ≫ 𝟙 _)
        simp only [H.map_id, Category.comp_id]
        rw [Category.assoc, H.counit_naturality, ← Category.assoc, α.app_ε]
      · simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc]
        ext X
        simp only [NatTrans.comp_app, Endofunctor.iterate.map.succ_app,
          Endofunctor.iterate.map.zero, NatTrans.id_app]
        change (G.map (G.ε.app X) ≫ 𝟙 _) ≫ (α.app X ≫ H.map (𝟙 X)) =
          (α.app (G.obj X) ≫ H.map (α.app X ≫ H.map (𝟙 X))) ≫
            (H.map (H.ε.app X) ≫ 𝟙 _)
        simp only [H.map_id, Category.comp_id]
        rw [Category.assoc, ← H.map_comp, α.app_ε]
        simpa only [Functor.id_obj] using α.toNatTrans.naturality (G.ε.app X)
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        ext X
        simp only [NatTrans.comp_app]
        erw [Endofunctor.iterate.map.succ_app α.toNatTrans (n + 2)]
        change (G.ε.app ((Endofunctor.iterate G.toFunctor (n + 2)).obj X) ≫ 𝟙 _) ≫
            (Endofunctor.iterate.map α.toNatTrans (n + 2)).app X =
          (α.app ((Endofunctor.iterate G.toFunctor (n + 2)).obj X) ≫
            H.map ((Endofunctor.iterate.map α.toNatTrans (n + 2)).app X)) ≫
              (H.ε.app ((Endofunctor.iterate H.toFunctor (n + 2)).obj X) ≫ 𝟙 _)
        simp only [Category.comp_id]
        rw [Category.assoc, H.counit_naturality, ← Category.assoc, α.app_ε]
      · simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc]
        ext X
        simp only [NatTrans.comp_app]
        erw [Endofunctor.iterate.map.succ_app α.toNatTrans (n + 1),
          Endofunctor.iterate.map.succ_app α.toNatTrans (n + 2)]
        change G.map ((IteratedEndofunctor.face G.ε n j).app X) ≫
            (α.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj X) ≫
              H.map ((Endofunctor.iterate.map α.toNatTrans (n + 1)).app X)) =
          (α.app ((Endofunctor.iterate G.toFunctor (n + 2)).obj X) ≫
            H.map ((Endofunctor.iterate.map α.toNatTrans (n + 2)).app X)) ≫
              H.map ((IteratedEndofunctor.face H.ε n j).app X)
        rw [← Category.assoc]
        erw [α.toNatTrans.naturality]
        rw [Category.assoc, ← H.map_comp]
        have h := NatTrans.congr_app (ih j) X
        dsimp only [NatTrans.comp_app] at h
        erw [h, H.map_comp, Category.assoc]
        rfl

set_option backward.isDefEq.respectTransparency false in
private theorem resolution_degeneracy_naturality {G H : Comonad C} (α : G ⟶ H)
    (n : ℕ) (i : Fin (n + 1)) :
    IteratedEndofunctor.degeneracy G.δ n i ≫
        Endofunctor.iterate.map α.toNatTrans (n + 2) =
      Endofunctor.iterate.map α.toNatTrans (n + 1) ≫
        IteratedEndofunctor.degeneracy H.δ n i := by
  induction n with
  | zero =>
      ext X
      simp only [NatTrans.comp_app, Endofunctor.iterate.map.succ_app,
        Endofunctor.iterate.map.zero, NatTrans.id_app]
      change G.δ.app X ≫
          (α.app (G.obj X) ≫ H.map (α.app X ≫ H.map (𝟙 X))) =
        (α.app X ≫ H.map (𝟙 X)) ≫ H.δ.app X
      simpa only [H.map_id, Category.comp_id] using (α.app_δ X).symm
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [IteratedEndofunctor.degeneracy, Fin.lastCases_last]
        ext X
        simp only [NatTrans.comp_app]
        erw [Endofunctor.iterate.map.succ_app α.toNatTrans (n + 1),
          Endofunctor.iterate.map.succ_app α.toNatTrans (n + 2),
          Endofunctor.iterate.map.succ_app α.toNatTrans (n + 1)]
        change (G.δ.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj X) ≫ 𝟙 _) ≫
            (α.app (G.obj ((Endofunctor.iterate G.toFunctor (n + 1)).obj X)) ≫
              H.map (α.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj X) ≫
                H.map ((Endofunctor.iterate.map α.toNatTrans (n + 1)).app X))) =
          (α.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj X) ≫
            H.map ((Endofunctor.iterate.map α.toNatTrans (n + 1)).app X)) ≫
              (H.δ.app ((Endofunctor.iterate H.toFunctor (n + 1)).obj X) ≫ 𝟙 _)
        simp only [Category.comp_id, H.map_comp, Category.assoc]
        rw [← α.app_δ_assoc, ← H.delta_naturality, ← Category.assoc]
      · simp only [IteratedEndofunctor.degeneracy, Fin.lastCases_castSucc]
        ext X
        simp only [NatTrans.comp_app]
        erw [Endofunctor.iterate.map.succ_app α.toNatTrans (n + 1),
          Endofunctor.iterate.map.succ_app α.toNatTrans (n + 2)]
        change G.map ((IteratedEndofunctor.degeneracy G.δ n j).app X) ≫
            (α.app ((Endofunctor.iterate G.toFunctor (n + 2)).obj X) ≫
              H.map ((Endofunctor.iterate.map α.toNatTrans (n + 2)).app X)) =
          (α.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj X) ≫
            H.map ((Endofunctor.iterate.map α.toNatTrans (n + 1)).app X)) ≫
              H.map ((IteratedEndofunctor.degeneracy H.δ n j).app X)
        rw [← Category.assoc]
        erw [α.toNatTrans.naturality]
        rw [Category.assoc, ← H.map_comp]
        have h := NatTrans.congr_app (ih j) X
        dsimp only [NatTrans.comp_app] at h
        erw [h, H.map_comp, Category.assoc]
        rfl

set_option backward.isDefEq.respectTransparency false in
private theorem resolution_evalCode_naturality {G H : Comonad C} (α : G ⟶ H)
    {m n : ℕ} (code : SimplexCategory.HomCode m n) :
    EndofunctorResolution.simplicial.evalCode G.ε G.δ code ≫
        Endofunctor.iterate.map α.toNatTrans (m + 1) =
      Endofunctor.iterate.map α.toNatTrans (n + 1) ≫
        EndofunctorResolution.simplicial.evalCode H.ε H.δ code := by
  induction code with
  | id n =>
      dsimp only [EndofunctorResolution.simplicial.evalCode]
      change (𝟙 _ ≫ Endofunctor.iterate.map α.toNatTrans (n + 1)) =
        Endofunctor.iterate.map α.toNatTrans (n + 1) ≫
          𝟙 (Endofunctor.iterate H.toFunctor (n + 1))
      simp only [Category.id_comp, Category.comp_id]
  | face i code ih =>
      dsimp only [EndofunctorResolution.simplicial.evalCode]
      rw [Category.assoc, ih, ← Category.assoc, resolution_face_naturality, Category.assoc]
  | degeneracy i code ih =>
      dsimp only [EndofunctorResolution.simplicial.evalCode]
      rw [Category.assoc, resolution_degeneracy_naturality, ← Category.assoc, ih, Category.assoc]

variable {G : Comonad C}

variable (G : Comonad C)

end Comonad

namespace EndofunctorResolution.toComonad

end EndofunctorResolution.toComonad

end CategoryTheory
