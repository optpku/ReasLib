/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-!
# Projective-space section data

This file defines invertible module sheaves equipped with a finite generating family of global
sections, their isomorphism classes, and their contravariant pullback functor on schemes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ProjectiveSpaceDatum

end ProjectiveSpaceDatum

namespace ProjectiveSpaceDatum

private theorem sections_ext_top {X : Scheme.{u}} {M : X.Modules} {s t : M.sections}
    (h : s.1 (Opposite.op ⊤) = t.1 (Opposite.op ⊤)) : s = t := by
  apply PresheafOfModules.sections_ext
  intro U
  exact (s.2 (RingedSpace.topOpenRestriction U)).symm.trans
    ((congrArg (fun x ↦ M.val.map (RingedSpace.topOpenRestriction U) x) h).trans
      (t.2 (RingedSpace.topOpenRestriction U)))

private theorem sectionsPullback_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (s : M.sections) :
    (Scheme.Modules.sectionsPullback f M s).1 (Opposite.op ⊤) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
        (Opposite.op ⊤) (s.1 (Opposite.op ⊤)) := by
  change (((Scheme.Modules.pullback f).obj M).presheaf.map (𝟙 _)) _ = _
  simp
  rfl

private theorem sectionsPullback_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} (p : M ⟶ N) (s : M.sections) :
    SheafOfModules.sectionsMap ((Scheme.Modules.pullback f).map p)
        (Scheme.Modules.sectionsPullback f M s) =
      Scheme.Modules.sectionsPullback f N (SheafOfModules.sectionsMap p s) := by
  apply sections_ext_top
  change ((Scheme.Modules.pullback f).map p).val.app _
      ((Scheme.Modules.sectionsPullback f M s).1 _) =
    (Scheme.Modules.sectionsPullback f N (SheafOfModules.sectionsMap p s)).1 _
  rw [sectionsPullback_top, sectionsPullback_top]
  exact congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj N) ↦ k.val.app (Opposite.op ⊤) (s.1 _))
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality p).symm

end ProjectiveSpaceDatum

namespace ProjectiveSpaceDatumClass

end ProjectiveSpaceDatumClass

end AlgebraicGeometry
