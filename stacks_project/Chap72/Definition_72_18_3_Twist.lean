/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.Twist
public import stacks_project.Chap66.«66_26_0_1_Pushforward»
public import stacks_project.Chap66.Definition_66_24_1_Noetherian
public import stacks_project.Chap67.Lemma_67_24_2_FieldPoints
public import stacks_project.Chap67.Lemma_67_40_4
public import stacks_project.Chap67.Lemma_67_40_5
public import stacks_project.Chap69.Lemma_69_12_5_Monoidal
public import stacks_project.Chap72.Lemma_72_17_3_EulerCharacteristic

/-!
# Compatibility checks for algebraic-space intersection twists

The reusable tensor-twist API is owned by the canonical ReasLib intersection module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Intersection

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [Field k]
variable {X Z : AlgebraicSpace (Spec (CommRingCat.of k))}
variable (i : Z ⟶ X) [IsClosedImmersion i] 
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Z] {d : ℕ}

variable (n : Fin d → ℤ)

end AlgebraicGeometry.AlgebraicSpace.Modules.Intersection
