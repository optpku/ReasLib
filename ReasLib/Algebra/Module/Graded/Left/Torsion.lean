/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.Algebra.Module.Graded.Left.Category
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.RingTheory.GradedAlgebra.PositiveGenerators
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Torsion finitely generated graded modules

This file records eventual vanishing in high degree as the torsion Serre class.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace GradedModule.Left

variable {A : Type u} [CommRing A]
variable {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜]

/-- 0BXD: An integer-graded left module is torsion when its homogeneous pieces vanish in all
sufficiently large degrees. -/
@[stacks 0BXD]
def IsTorsion (M : Left 𝒜 ℤ) : Prop :=
  ∀ᶠ n : ℤ in Filter.atTop, M.grading n = ⊥

end GradedModule.Left
