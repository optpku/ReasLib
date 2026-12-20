/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DifferentialOperator
public import ReasLib.Algebra.Module.PrincipalParts.BaseChange
public import ReasLib.Algebra.Module.PrincipalParts.RingHom

import all ReasLib.Algebra.Module.PrincipalParts.Basic
import all ReasLib.Algebra.Module.PrincipalParts.RingHom

/-!
# Principal parts of a presheaf of modules

This file assembles the sectionwise principal-parts modules associated to a morphism of
commutative-ring presheaves into a presheaf of modules.  It is independent of a Grothendieck
topology; sheafification and universal properties belong to the ringed-site layer.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}} (φ : O₁ ⟶ O₂)
variable (F : PresheafOfModules (ringPresheaf O₂))

/-- The `k`-th principal-parts module of `F` over `φ`, evaluated at `X`. -/
abbrev module (k : ℕ) (X : Cᵒᵖ) : ModuleCat (O₂.obj X) :=
  _root_.PrincipalParts.RingHom.module (φ.app X).hom (F.obj X) k

/-- The universal class of a section in the objectwise principal-parts module. -/
noncomputable abbrev universalClass (k : ℕ) (X : Cᵒᵖ) (m : F.obj X) :
    module φ F k X :=
  _root_.PrincipalParts.RingHom.universalClass (φ.app X).hom (F.obj X) k m

private theorem hom_ext_universalClass (k : ℕ) (X : Cᵒᵖ)
    {N : ModuleCat (O₂.obj X)} {f g : module φ F k X ⟶ N}
    (h : ∀ m : F.obj X,
      f.hom (universalClass φ F k X m) = g.hom (universalClass φ F k X m)) : f = g := by
  letI : Algebra (O₁.obj X) (O₂.obj X) :=
    _root_.PrincipalParts.RingHom.algebra (φ.app X).hom
  letI : Module (O₁.obj X) (F.obj X) :=
    _root_.PrincipalParts.RingHom.sourceModule (φ.app X).hom (F.obj X)
  letI : IsScalarTower (O₁.obj X) (O₂.obj X) (F.obj X) :=
    IsScalarTower.of_compHom _ _ _
  letI : Module (O₁.obj X) N :=
    _root_.PrincipalParts.RingHom.sourceModule (φ.app X).hom N
  letI : IsScalarTower (O₁.obj X) (O₂.obj X) N := IsScalarTower.of_compHom _ _ _
  apply ModuleCat.hom_ext
  exact _root_.PrincipalParts.linearMap_ext k h

section Functoriality

variable {G H : PresheafOfModules (ringPresheaf O₂)}

end Functoriality

end PresheafOfModules.PrincipalParts
