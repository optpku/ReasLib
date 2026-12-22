/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Fppf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction

/-! # Topology transport of modules on a category fibred in groupoids -/

@[expose] public section

set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

private def inverseSection {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (y : N) : M := by
  classical
  exact if h : ∃ x, f x = y then h.choose else 0

private theorem inverseSection_left {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.LeftInverse (inverseSection f) f := by
  intro x
  dsimp [inverseSection]
  rw [dif_pos ⟨x, rfl⟩]
  exact hf.1 (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, f y = f x))

private theorem inverseSection_right {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.RightInverse (inverseSection f) f := by
  intro y
  dsimp [inverseSection]
  rw [dif_pos (hf.2 y)]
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
        rw [inverseSection_right _ (hf y)]
        rw [PresheafOfModules.naturality_apply]
        rw [inverseSection_right _ (hf x)] }

end AlgebraicGeometry.GroupoidsOver
