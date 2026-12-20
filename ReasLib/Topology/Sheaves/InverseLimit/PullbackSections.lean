/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.Sheaves.Pullback.Sections

/-!
# Sections of pullbacks over inverse limits

This module constructs the canonical comparison from sections pulled back from stages of an
inverse system of spaces to sections pulled back to its limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u v w

namespace TopCat.Sheaf.InverseLimit

variable {C : Type (w + 1)} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable {I : Type u} [Category.{v} I]
variable (F : I ⥤ TopCat.{w})

section

variable [HasLimit F]

/-- The map from a stagewise pullback section to the pullback section on the limit space. -/
noncomputable def pullbackSectionToLimitMap {i : I}
    (𝒢 : (F.obj i).Sheaf C)
    (U : CompactOpens (F.obj i)) (A : Over i) :
    ((((F.map A.hom)⁻¹).obj 𝒢).presheaf).obj
        (op ((Opens.map (F.map A.hom)).obj U.toOpens)) ⟶
      ((((limit.π F i)⁻¹).obj 𝒢).presheaf).obj
        (op ((Opens.map (limit.π F i)).obj U.toOpens)) :=
  PullbackSections.iteratedMap (limit.π F A.left) (F.map A.hom) 𝒢 U.toOpens ≫
    eqToHom (congrArg
      (fun k : limit F ⟶ F.obj i ↦
        ((((k⁻¹).obj 𝒢).presheaf).obj (op ((Opens.map k).obj U.toOpens))))
      (limit.w F A.hom))

end

end TopCat.Sheaf.InverseLimit
