/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap65.Lemma_65_7_1_Product
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap67.Lemma_67_24_2_FieldPoints
public import stacks_project.Chap78.Definition_78_5_1_Group

/-!
# Multiplicative group algebraic space

The multiplicative group algebraic space over an algebraic space `B` over a scheme `S` is the
fibre product `B ×_S 𝔾ₘ[S]`. Its `B`-points on a scheme `T` over `B` are the global units
`Γ(T.left, ⊤)ˣ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup

