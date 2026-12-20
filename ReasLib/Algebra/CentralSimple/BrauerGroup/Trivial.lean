/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/BrauerGroup/AlgClosed.lean
-/

module

public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group

/-! # The Brauer group of an algebraically closed field -/

@[expose] public section

namespace BrauerGroup

universe u v

variable (k : Type u) [Field k] [IsAlgClosed k] [Small.{v} k]

/-- Every Brauer class over an algebraically closed field is trivial. -/
@[stacks 074M "triviality of each Brauer class"]
theorem eq_one_of_isAlgClosed (x : BrauerGroup.{u, v} k) : x = 1 := by
  induction x using BrauerGroup.induction with | h A =>
  obtain ⟨_, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k A
  exact mk_eq_one_of_equiv_matrix e

@[stacks 074M]
noncomputable instance instUniqueOfIsAlgClosed : Unique (BrauerGroup.{u, v} k) where
  default := 1
  uniq := eq_one_of_isAlgClosed k

end BrauerGroup
