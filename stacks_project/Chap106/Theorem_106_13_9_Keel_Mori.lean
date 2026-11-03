/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap101.Definition_101_4_1_Separation
public import stacks_project.Chap101.Definition_101_7_2_QuasiCompact
public import stacks_project.Chap101.Definition_101_10_1_Integral
public import stacks_project.Chap101.Definition_101_15_2_UniversalHomeomorphism
public import stacks_project.Chap101.Lemma_101_5_1
public import stacks_project.Chap106.Definition_106_12_1_Moduli
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KeelMori
import StacksCheckRecall

/-!
# The Keel–Mori theorem

If the inertia morphism of an algebraic stack is finite, then the stack
admits a uniform categorical moduli space. That morphism is separated,
quasi-compact, and a universal homeomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Theorem 106.13.9 (Keel-Mori) (1). Let `X` be an algebraic stack. Assume
the inertia morphism `forget X : I_X ⟶ X` is finite. Then there exists a
uniform categorical moduli space `f : X ⟶ M.toGroupoids` that is separated,
quasi-compact, and a universal homeomorphism. -/

/- Theorem 106.13.9 (Keel-Mori) (2). Let `X` be an algebraic stack. Assume
the inertia morphism `forget X : I_X ⟶ X` is finite. A uniform categorical
moduli space `f : X ⟶ M.toGroupoids` is separated. -/

/- Theorem 106.13.9 (Keel-Mori) (3). Let `X` be an algebraic stack. Assume
the inertia morphism `forget X : I_X ⟶ X` is finite. A uniform categorical
moduli space `f : X ⟶ M.toGroupoids` is quasi-compact. -/

/- Theorem 106.13.9 (Keel-Mori) (4). Let `X` be an algebraic stack. Assume
the inertia morphism `forget X : I_X ⟶ X` is finite. A uniform categorical
moduli space `f : X ⟶ M.toGroupoids` is a universal homeomorphism. -/

end AlgebraicGeometry.AlgebraicStack
