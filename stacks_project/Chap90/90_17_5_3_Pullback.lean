/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroPullback
public import stacks_project.Chap90.Lemma_90_10_7_DualNumber
public import stacks_project.Chap90.«90_17_5_3_SquareZero»

/-!
# Square-zero pullbacks and their projections
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits ArtinianLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (A : ArtinianLocalAlgCat Λ k)
variable (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]

