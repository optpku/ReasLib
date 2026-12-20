/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves graded by a constant sheaf

A sheaf of `β`-graded types is modeled source-faithfully as a type-valued sheaf equipped with a
map to the constant sheaf on `β`.  Taking degree fibers converts this total-space presentation to
the canonical `GradedObject β (Sheaf J (Type w))` presentation used by pointwise constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type w)]

/-- The constant type-valued sheaf carrying the grading values. -/
abbrev gradingSheaf (β : Type w) : Sheaf J (Type w) :=
  (constantSheaf J (Type w)).obj β

/-- A `β`-graded sheaf is a type-valued sheaf with a degree map to the constant sheaf on `β`. -/
@[stacks 0FSF "sheaves of graded types"]
abbrev GradedSheaf (β : Type w) := Over (gradingSheaf J β)

namespace GradedSheaf

variable {J} {β : Type w}

/-- The underlying type-valued sheaf of a graded sheaf. -/
abbrev toSheaf (S : GradedSheaf J β) : Sheaf J (Type w) := S.left

/-- The degree morphism of a graded sheaf. -/
abbrev degree (S : GradedSheaf J β) : S.toSheaf ⟶ gradingSheaf J β := S.hom

/-- Sections of a graded sheaf over an object of the site. -/
abbrev sections (S : GradedSheaf J β) (U : Cᵒᵖ) : Type w := S.toSheaf.obj.obj U

/-- The locally constant section of the grading sheaf determined by `b : β`. -/
noncomputable def constantSection (U : Cᵒᵖ) (b : β) :
    (gradingSheaf J β).obj.obj U :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj β)).app U b

/-- The degree of a local section, viewed as a local section of the grading sheaf. -/
abbrev sectionDegree (S : GradedSheaf J β) (U : Cᵒᵖ) (s : S.sections U) :
    (gradingSheaf J β).obj.obj U :=
  S.degree.hom.app U s

end GradedSheaf

/-- A sheaf graded by a small type `β`, represented in `Type w` by its canonical universe lift. -/
@[stacks 0FSF "sheaves graded by a small type"]
abbrev SmallGradedSheaf (β : Type) := GradedSheaf J (ULift.{w} β)

/-- An integer-graded sheaf, with the universe lift of `ℤ` hidden from the public interface. -/
@[stacks 0FSF "integer-graded sheaves"]
abbrev IntGradedSheaf := SmallGradedSheaf J ℤ

namespace SmallGradedSheaf

variable {J} {β : Type}

end SmallGradedSheaf

end CategoryTheory

end
