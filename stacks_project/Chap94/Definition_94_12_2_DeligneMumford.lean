/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack
public import stacks_project.Chap94.Definition_94_12_2_Etale

/-!
# Deligne-Mumford stacks over a scheme

A Deligne-Mumford stack over a scheme `S` is an algebraic stack over `S` that
admits a scheme atlas which is surjective and étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace DeligneMumfordStack

end DeligneMumfordStack

end AlgebraicGeometry
