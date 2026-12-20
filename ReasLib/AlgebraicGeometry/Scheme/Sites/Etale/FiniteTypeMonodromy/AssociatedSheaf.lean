/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Forward
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Sheaves associated to discrete linear monodromy

Equivariant functions on geometric finite fibers form a module presheaf on
finite étale schemes. Left Kan extension and sheafification realize this
presheaf on the small étale site.
-/

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open scoped FintypeCatDiscrete

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeMonodromy.AssociatedSheaf

variable {X : Scheme.{u}} [IrreducibleSpace X]
variable (Λ : Type (u + 1)) [Ring Λ] (xbar : GeometricPoint X)

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- The linear map from the regular module with specified value at one. -/
private def sectionLinear (A : ModuleCat.{u + 1} Λ) (t : A) : ModuleCat.of Λ Λ ⟶ A :=
  ModuleCat.ofHom
    { toFun := fun a ↦ a • t
      map_add' := fun a b ↦ add_smul a b t
      map_smul' := fun a b ↦ mul_smul a b t }

/-- Local finite étale representatives of a section consist of actual common
small étale charts on which the section is the restriction of a finite étale section. -/
private abbrev unitRepresentatives
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etale) (s : F.obj.obj.obj (op U)) :=
  Σ V : X.Etale, Σ W : FiniteEtale X, Σ a : V ⟶ U,
    Σ b : V ⟶ (FiniteEtale.toEtale X).obj W,
      {t : F.obj.obj.obj (op ((FiniteEtale.toEtale X).obj W)) //
        F.obj.obj.map a.op s = F.obj.obj.map b.op t}

/-- The local chart of a finite étale representative maps to the test object. -/
private def unitArrow
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etale) (s : F.obj.obj.obj (op U)) (i : unitRepresentatives Λ F U s) : i.1 ⟶ U :=
  i.2.2.1

end AlgebraicGeometry.Scheme.FiniteTypeMonodromy.AssociatedSheaf
