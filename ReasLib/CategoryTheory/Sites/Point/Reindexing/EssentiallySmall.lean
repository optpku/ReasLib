/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.Fiber

/-!
# Fiber reindexing for essentially-small inverse systems

This is the ergonomic reindexing interface which derives the implementation
`InitiallySmall` instances from essential smallness.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v q w₀ w₁ w₂ v₀ v₁ v₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing

namespace EssentiallySmall

variable {C : Type u} [Category.{v} C]
variable {I : Type w₀} [Category.{v₀} I]
variable {I' : Type w₁} [Category.{v₁} I']
variable {S : Iᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} Iᵒᵖ] [EssentiallySmall.{q} I'ᵒᵖ]

/-- Internal smallness bridge used by the essentially-small reindexing interface. -/
local instance sourceInitiallySmallOfEssentiallySmall : InitiallySmall.{q} Iᵒᵖ :=
  initiallySmall_of_essentiallySmall Iᵒᵖ

/-- Internal smallness bridge used by the essentially-small reindexing interface. -/
local instance targetInitiallySmallOfEssentiallySmall : InitiallySmall.{q} I'ᵒᵖ :=
  initiallySmall_of_essentiallySmall I'ᵒᵖ

section Composition

variable {I'' : Type w₂} [Category.{v₂} I'']
variable [EssentiallySmall.{q} I''ᵒᵖ]
variable {T : I'ᵒᵖ ⥤ C} {U : I''ᵒᵖ ⥤ C}

/-- Internal smallness bridge for the final index category of an essentially-small composite. -/
local instance finalInitiallySmallOfEssentiallySmall : InitiallySmall.{q} I''ᵒᵖ :=
  initiallySmall_of_essentiallySmall I''ᵒᵖ

end Composition

end EssentiallySmall

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing
