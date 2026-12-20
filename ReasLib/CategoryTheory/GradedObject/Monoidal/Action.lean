/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Actions on graded objects

Homogeneous left-action maps assemble into a morphism from the convolution tensor product.  The
construction is independent of algebras, complexes, and sheaves, and complements the right-action
assembler used for graded monoid modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.GradedObject.Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {I : Type w} [AddMonoid I]

/-- Assemble homogeneous left-action maps into a morphism from the graded tensor product. -/
@[stacks 0FRS "homogeneous left-action assembler"]
noncomputable def leftActionHom (A M : GradedObject I C) [HasTensor A M]
    (act : ∀ i j : I, A i ⊗ M j ⟶ M (i + j)) : tensorObj A M ⟶ M :=
  fun _ ↦ tensorObjDesc (X₁ := A) (X₂ := M) fun i j h ↦
    act i j ≫ eqToHom (congrArg M h)

end CategoryTheory.GradedObject.Monoidal

end
