/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.TopologyTransport
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.RestrictionAdjunction
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Category
import ReasLib.CategoryTheory.Zigzag.Groupoid
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SpaceComparisonGeometry
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-! # Quasi-coherent modules on a represented category fibred in groupoids -/

@[expose] public section

set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
  CategoryTheory.ObjectProperty Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {F : AlgebraicSpace S} {X : GroupoidsOver S}

private def inverseSection {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (y : N) : M := by
  classical
  exact if h : ∃ x, f x = y then h.choose else 0

private theorem inverseSection_left {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.LeftInverse (inverseSection f) f := by
  intro x
  dsimp [inverseSection]
  rw [dite_eq_left ⟨x, rfl⟩]
  exact hf.1 (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, f y = f x))

private theorem inverseSection_right {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.RightInverse (inverseSection f) f := by
  intro y
  dsimp [inverseSection]
  rw [dite_eq_left (hf.2 y)]
  exact Exists.choose_spec (hf.2 y)

private def inverseModuleHom {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (hf : ∀ x, Function.Bijective (f.val.app x)) : N ⟶ M where
  val :=
    { app x := ModuleCat.ofHom
        ((f.val.app x).hom.inverse (inverseSection (f.val.app x))
          (inverseSection_left _ (hf x)) (inverseSection_right _ (hf x)))
      naturality := by
        intro x y a
        ext s
        apply (hf y).1
        change (f.val.app y) (inverseSection (f.val.app y) ((N.val.map a) s)) =
          (f.val.app y) ((M.val.map a) (inverseSection (f.val.app x) s))
        refine Eq.trans (inverseSection_right (f.val.app y) (hf y) ((N.val.map a) s)) ?_
        refine Eq.trans (congrArg (fun t : N.val.obj x => (N.val.map a) t)
          (inverseSection_right (f.val.app x) (hf x) s)).symm ?_
        exact (PresheafOfModules.naturality_apply f.val a
          (inverseSection (f.val.app x) s)).symm }

namespace QCoh

variable {Y : GroupoidsOver S} {G : AlgebraicSpace S}

end QCoh

end AlgebraicGeometry.GroupoidsOver
