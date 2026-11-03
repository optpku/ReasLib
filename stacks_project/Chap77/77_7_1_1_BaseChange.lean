/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap66.Lemma_66_29_2

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Map

/-!
# Base change of a module morphism on an algebraic space

Pulling a morphism of quasi-coherent modules on an algebraic space `X` back along the
projection `X ×_B T ⟶ X` associated to a test scheme `T` over `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable {T : Over S} (a : ofOver T ⟶ B) 

end AlgebraicGeometry.AlgebraicSpace.Modules
