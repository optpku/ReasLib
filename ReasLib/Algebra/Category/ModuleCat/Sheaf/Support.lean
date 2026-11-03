/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.Topology.Sheaf.Support

/-!
# Supports of sheaves of modules

This module specializes topological sheaf support to sheaves of modules over an arbitrary sheaf
of rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {𝒪 : X.Sheaf RingCat.{u}}

/-- Support of a local section of a sheaf of modules: the support of the same section in the
underlying additive sheaf. -/
@[stacks 01AU "local module-section support"]
abbrev localSectionSupport {U : Opens X} {ℱ : SheafOfModules 𝒪}
    (s : ℱ.val.obj (op U)) : Set U :=
  abelianSheafSectionSupport ((toSheaf 𝒪).obj ℱ) s

/-- Support of a sheaf of modules: the support of its underlying additive sheaf. -/
@[stacks 01AT "module support"]
abbrev support (ℱ : SheafOfModules 𝒪) : Set X :=
  abelianSheafSupport ((toSheaf 𝒪).obj ℱ)

/-- The object property of module sheaves supported on a prescribed subset. -/
@[stacks 01AT "module support property"]
abbrev supportedOn (T : Set X) : ObjectProperty (SheafOfModules 𝒪) :=
  fun M ↦ support M ⊆ T

namespace supportedOn

end supportedOn

/-- Membership in `supportedOn` is exactly the corresponding support inclusion. -/
@[simp]
theorem mem_supportedOn_iff (T : Set X) (M : SheafOfModules 𝒪) :
    supportedOn T M ↔ support M ⊆ T := Iff.rfl

/-- Support of a global module section: the points where its germ is nonzero. -/
@[stacks 01AT "global section support"]
abbrev sectionSupport {M : SheafOfModules 𝒪} (s : M.sections) : Set X :=
  abelianSheafGlobalSectionSupport
    ((toSheaf 𝒪).obj M : X.Sheaf AddCommGrpCat.{u}) (s.val (op (⊤ : Opens X)))

end SheafOfModules
